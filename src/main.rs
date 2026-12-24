use std::collections::VecDeque;
use std::fs;

/// Public handlebody 1-skeleton with disjoint meridian disk intersection labels.
/// `edge_label[e]` in {-g, ..., 0, ..., +g} gives the signed crossing with meridian disks
/// along the reference orientation `ends[e].0 -> ends[e].1`.
#[derive(Clone, Debug)]
pub struct HandlebodyInstance {
    pub v_count: usize,
    pub e_count: usize,
    pub genus: usize,
    pub in_n_v: Vec<bool>,
    pub in_n_e: Vec<bool>,
    pub ends: Vec<(usize, usize)>,
    pub edge_label: Vec<i32>,
}

/// Complete Circom witness matching `HandlebodySpineProof(V, E, K, G_GENUS, T_MAX, S_MAX)`.
#[derive(Clone, Debug)]
pub struct SpineCircuitWitness {
    pub v_a: Vec<u8>,
    pub g_e: Vec<u8>,
    pub t_dir: Vec<[u8; 2]>,
    pub h: Vec<usize>,
    pub is_root: Vec<u8>,
    pub walk_v: Vec<Vec<usize>>,
    pub step_edge: Vec<Vec<usize>>,
    pub is_fwd: Vec<Vec<u8>>,
    pub is_bwd: Vec<Vec<u8>>,
    pub do_pop: Vec<Vec<u8>>,
}

/// Freely reduce a word in the free group F_g (0 represents identity and is stripped).
pub fn free_reduce(word: &[i32]) -> Vec<i32> {
    let mut stack: Vec<i32> = Vec::with_capacity(word.len());
    for &sym in word {
        if sym == 0 {
            continue;
        }
        if let Some(&top) = stack.last() {
            if top + sym == 0 {
                stack.pop();
                continue;
            }
        }
        stack.push(sym);
    }
    stack
}

pub fn word_inverse(word: &[i32]) -> Vec<i32> {
    word.iter().rev().map(|&x| -x).collect()
}

pub fn word_concat_reduce(a: &[i32], b: &[i32]) -> Vec<i32> {
    let mut combined = Vec::with_capacity(a.len() + b.len());
    combined.extend_from_slice(a);
    combined.extend_from_slice(b);
    free_reduce(&combined)
}

fn sym_order(x: i32) -> i32 {
    if x > 0 { 2 * x } else { 2 * (-x) + 1 }
}

fn nielsen_key(w: &[i32]) -> (usize, Vec<i32>) {
    let fwd: Vec<i32> = w.iter().map(|&x| sym_order(x)).collect();
    let inv: Vec<i32> = word_inverse(w).iter().map(|&x| sym_order(x)).collect();
    let min_lex = if fwd <= inv { fwd } else { inv };
    (w.len(), min_lex)
}

/// Performs Nielsen reduction on a g-tuple of reduced words in F_g.
/// Returns `Ok(gen_exprs)` where `gen_exprs[j]` expresses standard generator `+(j+1)`
/// as a sequence of signed 1-based indices into `cycle_words`, or `Err` if the tuple
/// does NOT generate F_g (e.g., commutator subgroups that fool H_1 homology).
pub fn nielsen_solve_generators(
    cycle_words: &[Vec<i32>],
    genus: usize,
) -> Result<Vec<Vec<i32>>, String> {
    if cycle_words.len() != genus {
        return Err(format!("Expected {} fundamental cycles, got {}", genus, cycle_words.len()));
    }

    let mut words: Vec<Vec<i32>> = cycle_words.iter().map(|w| free_reduce(w)).collect();
    let mut exprs: Vec<Vec<i32>> = (0..genus).map(|i| vec![(i + 1) as i32]).collect();

    loop {
        let mut improved = false;
        'outer: for i in 0..genus {
            for j in 0..genus {
                if i == j {
                    continue;
                }
                let key_i = nielsen_key(&words[i]);
                let wi = &words[i];
                let wj = &words[j];
                let wj_inv = word_inverse(wj);
                let ei = &exprs[i];
                let ej = &exprs[j];
                let ej_inv = word_inverse(ej);

                let candidates = [
                    (word_concat_reduce(wi, wj), word_concat_reduce(ei, ej)),
                    (word_concat_reduce(wi, &wj_inv), word_concat_reduce(ei, &ej_inv)),
                    (word_concat_reduce(wj, wi), word_concat_reduce(ej, ei)),
                    (word_concat_reduce(&wj_inv, wi), word_concat_reduce(&ej_inv, ei)),
                ];

                for (cand_w, cand_e) in candidates {
                    if nielsen_key(&cand_w) < key_i {
                        words[i] = cand_w;
                        exprs[i] = cand_e;
                        improved = true;
                        break 'outer;
                    }
                }
            }
        }
        if !improved {
            break;
        }
    }

    let mut gen_exprs: Vec<Option<Vec<i32>>> = vec![None; genus];
    for i in 0..genus {
        if words[i].len() != 1 {
            return Err(format!(
                "Not a basis of F_{}: Nielsen-reduced word {} has length {} ({:?})",
                genus, i, words[i].len(), words[i]
            ));
        }
        let sym = words[i][0];
        let g_idx = (sym.abs() as usize) - 1;
        if g_idx >= genus || gen_exprs[g_idx].is_some() {
            return Err("Reduced words do not cover all generators uniquely".to_string());
        }
        gen_exprs[g_idx] = Some(if sym > 0 {
            exprs[i].clone()
        } else {
            word_inverse(&exprs[i])
        });
    }

    Ok(gen_exprs.into_iter().map(|opt| opt.unwrap()).collect())
}

/// Builds a spanning arborescence, extracts real fundamental cycles via tree paths,
/// solves for generator loops via Nielsen reduction, and emits a verified Circom witness.
pub fn generate_spine_witness(
    inst: &HandlebodyInstance,
    v_a: &[bool],
    g_e: &[bool],
    root: usize,
    t_max: usize,
    s_max: usize,
) -> Result<SpineCircuitWitness, String> {
    if v_a.len() != inst.v_count || g_e.len() != inst.e_count {
        return Err("Witness vector dimensions mismatch".to_string());
    }
    if !v_a[root] || !inst.in_n_v[root] {
        return Err("Root must be active and inside N".to_string());
    }

    for v in 0..inst.v_count {
        if v_a[v] && !inst.in_n_v[v] {
            return Err(format!("Vertex {} not inside N", v));
        }
    }
    for e in 0..inst.e_count {
        if g_e[e] {
            let (u, w) = inst.ends[e];
            if !inst.in_n_e[e] || !v_a[u] || !v_a[w] {
                return Err(format!("Edge {} violates inclusion or incidence", e));
            }
        }
    }

    let mut t_dir = vec![[0u8; 2]; inst.e_count];
    let mut h = vec![0usize; inst.v_count];
    let mut visited = vec![false; inst.v_count];
    let mut parent: Vec<Option<(usize, usize, bool)>> = vec![None; inst.v_count];

    let mut queue = VecDeque::new();
    visited[root] = true;
    queue.push_back((root, 0usize));

    while let Some((curr, depth)) = queue.pop_front() {
        h[curr] = depth;
        for (e_idx, &(u, w)) in inst.ends.iter().enumerate() {
            if !g_e[e_idx] {
                continue;
            }
            if u == curr && !visited[w] {
                visited[w] = true;
                t_dir[e_idx][0] = 1;
                parent[w] = Some((u, e_idx, true));
                queue.push_back((w, depth + 1));
            } else if w == curr && !visited[u] {
                visited[u] = true;
                t_dir[e_idx][1] = 1;
                parent[u] = Some((w, e_idx, false));
                queue.push_back((u, depth + 1));
            }
        }
    }

    let mut active_v = 0usize;
    for v in 0..inst.v_count {
        if v_a[v] {
            active_v += 1;
            if !visited[v] {
                return Err(format!("Graph is disconnected: active vertex {} unreachable", v));
            }
        }
    }
    let active_e: usize = g_e.iter().filter(|&&x| x).count();
    if active_e + 1 != active_v + inst.genus {
        return Err(format!(
            "Rank mismatch: |E_G| - |V_G| + 1 = {} != genus {}",
            (active_e as isize) - (active_v as isize) + 1,
            inst.genus
        ));
    }

    let path_from_root = |target: usize| -> Vec<(usize, bool)> {
        let mut rev_steps = Vec::new();
        let mut cur = target;
        while let Some((p_v, e_idx, fwd)) = parent[cur] {
            rev_steps.push((e_idx, fwd));
            cur = p_v;
        }
        rev_steps.reverse();
        rev_steps
    };

    let mut cycle_paths: Vec<Vec<(usize, bool)>> = Vec::new();
    let mut cycle_words: Vec<Vec<i32>> = Vec::new();

    for (e_idx, &(u, w)) in inst.ends.iter().enumerate() {
        if g_e[e_idx] && t_dir[e_idx][0] == 0 && t_dir[e_idx][1] == 0 {
            let mut path = path_from_root(u);
            path.push((e_idx, true));
            let mut back = path_from_root(w);
            back.reverse();
            for (be, bfwd) in back {
                path.push((be, !bfwd));
            }

            let mut simplified_path: Vec<(usize, bool)> = Vec::new();
            for step in path {
                if let Some(&last) = simplified_path.last() {
                    if last.0 == step.0 && last.1 != step.1 {
                        simplified_path.pop();
                        continue;
                    }
                }
                simplified_path.push(step);
            }

            let raw_word: Vec<i32> = simplified_path
                .iter()
                .map(|&(ei, fwd)| if fwd { inst.edge_label[ei] } else { -inst.edge_label[ei] })
                .collect();

            cycle_paths.push(simplified_path);
            cycle_words.push(free_reduce(&raw_word));
        }
    }

    let gen_exprs = nielsen_solve_generators(&cycle_words, inst.genus)?;

    let mut all_walk_v = Vec::with_capacity(inst.genus);
    let mut all_step_edge = Vec::with_capacity(inst.genus);
    let mut all_is_fwd = Vec::with_capacity(inst.genus);
    let mut all_is_bwd = Vec::with_capacity(inst.genus);
    let mut all_do_pop = Vec::with_capacity(inst.genus);

    for (j, expr) in gen_exprs.iter().enumerate() {
        let mut steps: Vec<(usize, bool)> = Vec::new();
        for &c_signed in expr {
            let c_idx = (c_signed.abs() as usize) - 1;
            let c_path = &cycle_paths[c_idx];
            if c_signed > 0 {
                steps.extend_from_slice(c_path);
            } else {
                for &(ei, fwd) in c_path.iter().rev() {
                    steps.push((ei, !fwd));
                }
            }
        }
        let mut clean_steps: Vec<(usize, bool)> = Vec::new();
        for st in steps {
            if let Some(&last) = clean_steps.last() {
                if last.0 == st.0 && last.1 != st.1 {
                    clean_steps.pop();
                    continue;
                }
            }
            clean_steps.push(st);
        }

        if clean_steps.len() > t_max {
            return Err(format!(
                "Generator {} walk length {} exceeds T_MAX={}",
                j + 1,
                clean_steps.len(),
                t_max
            ));
        }

        let mut walk_v = vec![root; t_max + 1];
        let mut step_edge = vec![0usize; t_max];
        let mut is_fwd = vec![0u8; t_max];
        let mut is_bwd = vec![0u8; t_max];
        let mut do_pop = vec![0u8; t_max];

        let mut cur_v = root;
        let mut stack: Vec<i32> = Vec::new();

        for t in 0..t_max {
            walk_v[t] = cur_v;
            if t < clean_steps.len() {
                let (e_idx, fwd) = clean_steps[t];
                let (u, w) = inst.ends[e_idx];
                step_edge[t] = e_idx;
                let lbl = if fwd {
                    assert_eq!(cur_v, u, "Walk discontinuity (fwd)");
                    cur_v = w;
                    is_fwd[t] = 1;
                    inst.edge_label[e_idx]
                } else {
                    assert_eq!(cur_v, w, "Walk discontinuity (bwd)");
                    cur_v = u;
                    is_bwd[t] = 1;
                    -inst.edge_label[e_idx]
                };

                if lbl != 0 {
                    if let Some(&top) = stack.last() {
                        if top + lbl == 0 {
                            stack.pop();
                            do_pop[t] = 1;
                        } else {
                            stack.push(lbl);
                        }
                    } else {
                        stack.push(lbl);
                    }
                    if stack.len() > s_max {
                        return Err(format!("Stack depth {} exceeds S_MAX={}", stack.len(), s_max));
                    }
                }
            }
            walk_v[t + 1] = cur_v;
        }

        if cur_v != root || stack != vec![(j + 1) as i32] {
            return Err(format!(
                "Internal verification failed for generator {}: end_v={}, stack={:?}",
                j + 1, cur_v, stack
            ));
        }

        all_walk_v.push(walk_v);
        all_step_edge.push(step_edge);
        all_is_fwd.push(is_fwd);
        all_is_bwd.push(is_bwd);
        all_do_pop.push(do_pop);
    }

    let mut is_root = vec![0u8; inst.v_count];
    is_root[root] = 1;

    Ok(SpineCircuitWitness {
        v_a: v_a.iter().map(|&b| b as u8).collect(),
        g_e: g_e.iter().map(|&b| b as u8).collect(),
        t_dir,
        h,
        is_root,
        walk_v: all_walk_v,
        step_edge: all_step_edge,
        is_fwd: all_is_fwd,
        is_bwd: all_is_bwd,
        do_pop: all_do_pop,
    })
}

/// Serializes public + private inputs into Circom-compatible `input.json`.
pub fn to_circom_json(inst: &HandlebodyInstance, w: &SpineCircuitWitness) -> String {
    fn fmt_vec<T: std::fmt::Display>(v: &[T]) -> String {
        let items: Vec<String> = v.iter().map(|x| format!("\"{}\"", x)).collect();
        format!("[{}]", items.join(", "))
    }
    fn fmt_2d<T: std::fmt::Display>(m: &[Vec<T>]) -> String {
        let rows: Vec<String> = m.iter().map(|r| fmt_vec(r)).collect();
        format!("[{}]", rows.join(", "))
    }
    let in_n_v: Vec<u8> = inst.in_n_v.iter().map(|&b| b as u8).collect();
    let in_n_e: Vec<u8> = inst.in_n_e.iter().map(|&b| b as u8).collect();
    let ends_2d: Vec<Vec<usize>> = inst.ends.iter().map(|&(u, v)| vec![u, v]).collect();
    let t_dir_2d: Vec<Vec<u8>> = w.t_dir.iter().map(|a| vec![a[0], a[1]]).collect();

    format!(
        "{{\n  \"inN_v\": {},\n  \"inN_e\": {},\n  \"ends\": {},\n  \"edge_label\": {},\n  \"v_A\": {},\n  \"g_e\": {},\n  \"t_dir\": {},\n  \"h\": {},\n  \"is_root\": {},\n  \"walk_v\": {},\n  \"step_edge\": {},\n  \"is_fwd\": {},\n  \"is_bwd\": {},\n  \"do_pop\": {}\n}}\n",
        fmt_vec(&in_n_v),
        fmt_vec(&in_n_e),
        fmt_2d(&ends_2d),
        fmt_vec(&inst.edge_label.iter().map(|&x| if x >= 0 { x.to_string() } else { format!("2188824287183927522224640574525727508854836440041603434369820418657580{:07}", 8495617i64 + (x as i64)) }).collect::<Vec<String>>()),
        fmt_vec(&w.v_a),
        fmt_vec(&w.g_e),
        fmt_2d(&t_dir_2d),
        fmt_vec(&w.h),
        fmt_vec(&w.is_root),
        fmt_2d(&w.walk_v),
        fmt_2d(&w.step_edge),
        fmt_2d(&w.is_fwd),
        fmt_2d(&w.is_bwd),
        fmt_2d(&w.do_pop),
    )
}

/// Builds a concrete genus-2 handlebody (V=8, E=12) with a valid twisted spine
/// whose fundamental cycles generate F_2 via {a*b, a} (requires Nielsen reduction).
pub fn sample_genus2_instance() -> (HandlebodyInstance, Vec<bool>, Vec<bool>) {
    let inst = HandlebodyInstance {
        v_count: 8,
        e_count: 12,
        genus: 2,
        in_n_v: vec![true; 8],
        in_n_e: vec![true; 12],
        ends: vec![
            (0, 1), // e0: tree, label 0
            (1, 2), // e1: tree, label +1 (crosses D_1)
            (2, 3), // e2: tree, label 0
            (3, 0), // e3: cycle 1 closure, label +2 (crosses D_2) => cycle word = [+1, +2] = a*b
            (0, 4), // e4: tree, label 0
            (4, 5), // e5: tree, label +1 (crosses D_1)
            (5, 0), // e6: cycle 2 closure, label 0 => cycle word = [+1] = a
            (2, 6), // e7: unused chord in N
            (6, 7), // e8: unused chord in N
            (7, 3), // e9: unused chord in N
            (1, 4), // e10: unused chord in N
            (5, 6), // e11: unused chord in N
        ],
        edge_label: vec![0, 1, 0, 2, 0, 1, 0, 0, 2, -1, 0, 0],
    };
    let v_a = vec![true, true, true, true, true, true, false, false];
    let g_e = vec![true, true, true, true, true, true, true, false, false, false, false, false];
    (inst, v_a, g_e)
}

fn main() {
    let (inst, v_a, g_e) = sample_genus2_instance();
    let witness = generate_spine_witness(&inst, &v_a, &g_e, 0, 16, 10)
        .expect("Failed to generate valid genus-2 spine witness");
    let json = to_circom_json(&inst, &witness);
    fs::write("input.json", &json).expect("Failed to write input.json");
    println!("Generated verified pi_1-sound genus-2 spine witness -> input.json");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_genus2_twisted_spine() {
        let (inst, v_a, g_e) = sample_genus2_instance();
        let res = generate_spine_witness(&inst, &v_a, &g_e, 0, 16, 10);
        assert!(res.is_ok(), "Valid twisted genus-2 spine should pass: {:?}", res);
    }

    #[test]
    fn test_reject_commutator_attack_that_fools_h1() {
        let w1: Vec<i32> = vec![1, 1, 2, -1, -2];
        let w2: Vec<i32> = vec![2];
        let m00: i32 = w1.iter().filter(|&&x| x.abs() == 1).map(|&x| x.signum()).sum();
        let m01: i32 = w1.iter().filter(|&&x| x.abs() == 2).map(|&x| x.signum()).sum();
        let m10: i32 = w2.iter().filter(|&&x| x.abs() == 1).map(|&x| x.signum()).sum();
        let m11: i32 = w2.iter().filter(|&&x| x.abs() == 2).map(|&x| x.signum()).sum();
        assert_eq!((m00, m01, m10, m11), (1, 0, 0, 1));

        let res = nielsen_solve_generators(&[w1, w2], 2);
        assert!(res.is_err(), "Commutator attack MUST be rejected in pi_1!");
    }

    #[test]
    fn test_reject_disconnected_subgraph() {
        let (inst, mut v_a, mut g_e) = sample_genus2_instance();
        v_a[6] = true;
        v_a[7] = true;
        g_e[8] = true;
        let res = generate_spine_witness(&inst, &v_a, &g_e, 0, 16, 10);
        assert!(res.is_err(), "Disconnected graph MUST be rejected!");
    }
}