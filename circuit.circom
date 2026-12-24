pragma circom 2.1.0;

// -----------------------------------------------------------------------------
// Basic zero-dependency gadgets (strictly R1CS quadratic)
// -----------------------------------------------------------------------------
template Num2Bits(n) {
    signal input in;
    signal output out[n];
    var lc1 = 0;
    var e2 = 1;
    for (var i = 0; i < n; i++) {
        out[i] <-- (in >> i) & 1;
        out[i] * (out[i] - 1) === 0;
        lc1 += out[i] * e2;
        e2 = e2 + e2;
    }
    lc1 === in;
}

template IsZero() {
    signal input in;
    signal output out;
    signal inv;
    inv <-- in != 0 ? 1 / in : 0;
    out <== -in * inv + 1;
    in * out === 0;
}

template IsEqual() {
    signal input in[2];
    signal output out;
    component isz = IsZero();
    isz.in <== in[1] - in[0];
    out <== isz.out;
}

// -----------------------------------------------------------------------------
// 1. Spanning Arborescence + Euler Rank Enforcer
//    Proves: G subset N, G is connected, |V_G| >= 1, and beta_1(G) = G_GENUS.
// -----------------------------------------------------------------------------
template SpanningArborescenceEnforcer(V, E, K, G_GENUS) {
    signal input inN_v[V];
    signal input inN_e[E];
    signal input ends[E][2];

    signal input v_A[V];
    signal input g_e[E];
    signal input t_dir[E][2];
    signal input h[V];
    signal input is_root[V];

    signal output root_v;

    component h_bits[V];
    var sum_vA = 0;
    var sum_roots = 0;
    var root_acc = 0;

    for (var v = 0; v < V; v++) {
        v_A[v] * (1 - v_A[v]) === 0;
        v_A[v] * (1 - inN_v[v]) === 0;

        h_bits[v] = Num2Bits(K);
        h_bits[v].in <== h[v];

        is_root[v] * (1 - is_root[v]) === 0;
        is_root[v] * (1 - v_A[v]) === 0;
        is_root[v] * h[v] === 0;

        sum_roots += is_root[v];
        sum_vA += v_A[v];
        root_acc += v * is_root[v];
    }
    sum_roots === 1;
    root_v <== root_acc;

    component eq_u[E][V];
    component eq_w[E][V];
    signal u_act_t[E][V];
    signal w_act_t[E][V];
    signal hu_t[E][V];
    signal hw_t[E][V];
    signal in_from_0[E][V];
    signal in_from_1[E][V];

    var sum_ge = 0;
    for (var e = 0; e < E; e++) {
        g_e[e] * (1 - g_e[e]) === 0;
        g_e[e] * (1 - inN_e[e]) === 0;

        t_dir[e][0] * (1 - t_dir[e][0]) === 0;
        t_dir[e][1] * (1 - t_dir[e][1]) === 0;
        (t_dir[e][0] + t_dir[e][1]) * (1 - g_e[e]) === 0;
        t_dir[e][0] * t_dir[e][1] === 0;

        var sum_eq_u = 0;
        var sum_eq_w = 0;
        var u_active = 0;
        var w_active = 0;
        var h_u = 0;
        var h_w = 0;

        for (var v = 0; v < V; v++) {
            eq_u[e][v] = IsEqual();
            eq_u[e][v].in[0] <== ends[e][0];
            eq_u[e][v].in[1] <== v;
            sum_eq_u += eq_u[e][v].out;

            eq_w[e][v] = IsEqual();
            eq_w[e][v].in[0] <== ends[e][1];
            eq_w[e][v].in[1] <== v;
            sum_eq_w += eq_w[e][v].out;

            u_act_t[e][v] <== eq_u[e][v].out * v_A[v];
            w_act_t[e][v] <== eq_w[e][v].out * v_A[v];
            u_active += u_act_t[e][v];
            w_active += w_act_t[e][v];

            hu_t[e][v] <== eq_u[e][v].out * h[v];
            hw_t[e][v] <== eq_w[e][v].out * h[v];
            h_u += hu_t[e][v];
            h_w += hw_t[e][v];

            // t_dir[e][0] is u -> w (incoming to w); t_dir[e][1] is w -> u (incoming to u)
            in_from_0[e][v] <== eq_w[e][v].out * t_dir[e][0];
            in_from_1[e][v] <== eq_u[e][v].out * t_dir[e][1];
        }

        // Enforce valid endpoint indices and subgraph incidence
        sum_eq_u === 1;
        sum_eq_w === 1;
        g_e[e] * (1 - u_active) === 0;
        g_e[e] * (1 - w_active) === 0;

        // Strict height increment along tree edges prevents cycles
        t_dir[e][0] * (h_w - h_u - 1) === 0;
        t_dir[e][1] * (h_u - h_w - 1) === 0;

        sum_ge += g_e[e];
    }

    // Every active non-root vertex has in-degree 1 in T; root and inactive vertices have 0
    signal req_in[V];
    for (var v = 0; v < V; v++) {
        var inc = 0;
        for (var e = 0; e < E; e++) {
            inc += in_from_0[e][v] + in_from_1[e][v];
        }
        req_in[v] <== v_A[v] * (1 - is_root[v]);
        inc === req_in[v];
    }

    // Rank condition: beta_1(G) = |E_G| - |V_G| + 1 = G_GENUS
    sum_ge - sum_vA + 1 === G_GENUS;
}

// -----------------------------------------------------------------------------
// 2. Free-Group Pi_1 Generator Surjectivity Verifier (Exact Stack Reduction)
//    Proves existence of a closed walk in G based at root_v whose meridian
//    intersection word reduces in F_g to the exact generator +TARGET_GEN.
// -----------------------------------------------------------------------------
template Pi1GeneratorLoopVerifier(E, T_MAX, S_MAX, TARGET_GEN) {
    signal input root_v;
    signal input g_e[E];
    signal input ends[E][2];
    signal input edge_label[E]; // in {-g, ..., 0, ..., +g} for fixed orientation u -> w

    signal input walk_v[T_MAX + 1];
    signal input step_edge[T_MAX];
    signal input is_fwd[T_MAX];
    signal input is_bwd[T_MAX];
    signal input do_pop[T_MAX];

    walk_v[0] === root_v;
    walk_v[T_MAX] === root_v;

    signal sp[T_MAX + 1];
    signal stack[T_MAX + 1][S_MAX];

    sp[0] <== 0;
    for (var s = 0; s < S_MAX; s++) {
        stack[0][s] <== 0;
    }

    component eq_e[T_MAX][E];
    signal sel_act[T_MAX][E];
    signal sel_u[T_MAX][E];
    signal sel_w[T_MAX][E];
    signal sel_lbl[T_MAX][E];

    signal is_move[T_MAX];
    signal lbl_f[T_MAX];
    signal lbl_b[T_MAX];
    signal lbl[T_MAX];

    component isz_lbl[T_MAX];
    signal do_noop[T_MAX];
    signal do_push[T_MAX];

    component eq_sp[T_MAX][S_MAX];
    component eq_spm1[T_MAX][S_MAX];
    signal top_term[T_MAX][S_MAX];
    signal write_here[T_MAX][S_MAX];
    signal clear_here[T_MAX][S_MAX];
    signal keep_here[T_MAX][S_MAX];
    signal kept_val[T_MAX][S_MAX];
    signal pushed_val[T_MAX][S_MAX];

    for (var t = 0; t < T_MAX; t++) {
        // Select edge properties for step_edge[t]
        var sum_eq_e = 0;
        var e_active = 0;
        var e_u = 0;
        var e_w = 0;
        var e_lbl = 0;
        for (var e = 0; e < E; e++) {
            eq_e[t][e] = IsEqual();
            eq_e[t][e].in[0] <== step_edge[t];
            eq_e[t][e].in[1] <== e;
            sum_eq_e += eq_e[t][e].out;

            sel_act[t][e] <== eq_e[t][e].out * g_e[e];
            sel_u[t][e]   <== eq_e[t][e].out * ends[e][0];
            sel_w[t][e]   <== eq_e[t][e].out * ends[e][1];
            sel_lbl[t][e] <== eq_e[t][e].out * edge_label[e];

            e_active += sel_act[t][e];
            e_u      += sel_u[t][e];
            e_w      += sel_w[t][e];
            e_lbl    += sel_lbl[t][e];
        }
        sum_eq_e === 1;

        // Walk continuity inside G
        is_fwd[t] * (1 - is_fwd[t]) === 0;
        is_bwd[t] * (1 - is_bwd[t]) === 0;
        is_fwd[t] * is_bwd[t] === 0;
        is_move[t] <== is_fwd[t] + is_bwd[t];

        is_move[t] * (1 - e_active) === 0;
        (1 - is_move[t]) * (walk_v[t + 1] - walk_v[t]) === 0;
        is_fwd[t] * (walk_v[t] - e_u) === 0;
        is_fwd[t] * (walk_v[t + 1] - e_w) === 0;
        is_bwd[t] * (walk_v[t] - e_w) === 0;
        is_bwd[t] * (walk_v[t + 1] - e_u) === 0;

        // Signed meridian crossing symbol in {-g, ..., +g}
        lbl_f[t] <== is_fwd[t] * e_lbl;
        lbl_b[t] <== is_bwd[t] * e_lbl;
        lbl[t] <== lbl_f[t] - lbl_b[t];

        // Stack transition in free group F_g
        isz_lbl[t] = IsZero();
        isz_lbl[t].in <== lbl[t];
        do_noop[t] <== isz_lbl[t].out;

        do_pop[t] * (1 - do_pop[t]) === 0;
        do_pop[t] * do_noop[t] === 0;
        do_push[t] <== 1 - do_noop[t] - do_pop[t];

        var sum_eq_sp = 0;
        var sum_eq_spm1 = 0;
        var top_val = 0;

        for (var s = 0; s < S_MAX; s++) {
            eq_sp[t][s] = IsEqual();
            eq_sp[t][s].in[0] <== sp[t];
            eq_sp[t][s].in[1] <== s;
            sum_eq_sp += eq_sp[t][s].out;

            eq_spm1[t][s] = IsEqual();
            eq_spm1[t][s].in[0] <== sp[t] - 1;
            eq_spm1[t][s].in[1] <== s;
            sum_eq_spm1 += eq_spm1[t][s].out;

            top_term[t][s] <== eq_spm1[t][s].out * stack[t][s];
            top_val += top_term[t][s];

            write_here[t][s] <== do_push[t] * eq_sp[t][s].out;
            clear_here[t][s] <== do_pop[t] * eq_spm1[t][s].out;
            keep_here[t][s]  <== 1 - write_here[t][s] - clear_here[t][s];

            kept_val[t][s]   <== keep_here[t][s] * stack[t][s];
            pushed_val[t][s] <== write_here[t][s] * lbl[t];
            stack[t + 1][s]  <== kept_val[t][s] + pushed_val[t][s];
        }

        // Prevent overflow on push and underflow on pop; enforce inverse cancellation
        do_push[t] * (1 - sum_eq_sp) === 0;
        do_pop[t]  * (1 - sum_eq_spm1) === 0;
        do_pop[t]  * (top_val + lbl[t]) === 0;

        sp[t + 1] <== sp[t] + do_push[t] - do_pop[t];
    }

    // Final reduced word in F_g must equal single generator +TARGET_GEN
    sp[T_MAX] === 1;
    stack[T_MAX][0] === TARGET_GEN;
}

// -----------------------------------------------------------------------------
// 3. Top-Level Homotopy Spine Circuit
//    By Hopfian property of F_g + Whitehead's theorem:
//    (G connected, beta_1(G) = g) & (pi_1(G) ->> F_g)  ==>  pi_1(G) ~= pi_1(N)
// -----------------------------------------------------------------------------
template HandlebodySpineProof(V, E, K, G_GENUS, T_MAX, S_MAX) {
    // Public statement (handlebody complex and meridian disk labels)
    signal input inN_v[V];
    signal input inN_e[E];
    signal input ends[E][2];
    signal input edge_label[E];

    // Private witness (hidden graph G, arborescence, and generator loops)
    signal input v_A[V];
    signal input g_e[E];
    signal input t_dir[E][2];
    signal input h[V];
    signal input is_root[V];

    signal input walk_v[G_GENUS][T_MAX + 1];
    signal input step_edge[G_GENUS][T_MAX];
    signal input is_fwd[G_GENUS][T_MAX];
    signal input is_bwd[G_GENUS][T_MAX];
    signal input do_pop[G_GENUS][T_MAX];

    component arb = SpanningArborescenceEnforcer(V, E, K, G_GENUS);
    arb.inN_v <== inN_v;
    arb.inN_e <== inN_e;
    arb.ends <== ends;
    arb.v_A <== v_A;
    arb.g_e <== g_e;
    arb.t_dir <== t_dir;
    arb.h <== h;
    arb.is_root <== is_root;

    component gen_check[G_GENUS];
    for (var j = 0; j < G_GENUS; j++) {
        gen_check[j] = Pi1GeneratorLoopVerifier(E, T_MAX, S_MAX, j + 1);
        gen_check[j].root_v <== arb.root_v;
        gen_check[j].g_e <== g_e;
        gen_check[j].ends <== ends;
        gen_check[j].edge_label <== edge_label;
        gen_check[j].walk_v <== walk_v[j];
        gen_check[j].step_edge <== step_edge[j];
        gen_check[j].is_fwd <== is_fwd[j];
        gen_check[j].is_bwd <== is_bwd[j];
        gen_check[j].do_pop <== do_pop[j];
    }
}

// Default genus-2 instantiation matching src/main.rs witness generator
component main {public [inN_v, inN_e, ends, edge_label]} = HandlebodySpineProof(8, 12, 4, 2, 16, 10);