import Target

open SimpleGraph

private lemma mod_succ_eq_iff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + 1) % m = b ↔ (a + 1 = b ∨ (a + 1 = m ∧ b = 0)) := by
  by_cases h : a + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : a + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

private lemma two_lt_edist_of_no_short_path {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hn2 : ∀ w, ¬ (G.Adj u w ∧ G.Adj w v)) :
    (2 : ℕ∞) < G.edist u v := by
  by_contra h
  push Not at h
  have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
  rw [← hp] at h
  have hlen : p.length ≤ 2 := by exact_mod_cast h
  cases p with
  | nil => exact hne rfl
  | cons hadj1 p1 =>
    cases p1 with
    | nil => exact hnadj hadj1
    | cons hadj2 p2 =>
      cases p2 with
      | nil => exact hn2 _ ⟨hadj1, hadj2⟩
      | cons _ p3 =>
        simp [Walk.length] at hlen

private lemma walk_induce_length {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s) :
    (p.induce s hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [Walk.induce, Walk.length_cons]
    exact congrArg Nat.succ (ih _)

private lemma induce_edist_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) (u v : {x : V // G.connectedComponentMk x = C}) :
    (G.induce {x : V | G.connectedComponentMk x = C}).edist u v = G.edist u.1 v.1 := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨p, rfl⟩
    refine sInf_le ⟨p.induce {x : V | G.connectedComponentMk x = C} (fun w hw => ?_), ?_⟩
    · have hr : G.Reachable u.1 w := (p.takeUntil w hw).reachable
      exact (ConnectedComponent.eq.mpr hr.symm).trans u.2
    · exact congrArg Nat.cast (walk_induce_length p _)
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨p, rfl⟩
    exact sInf_le ⟨p.map (Embedding.induce _).toHom, congrArg Nat.cast (Walk.length_map _ _)⟩

private lemma degree_induce_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype {x : V // G.connectedComponentMk x = C}]
    (u : {x : V // G.connectedComponentMk x = C})
    [Fintype ((G.induce {x : V | G.connectedComponentMk x = C}).neighborSet u)] :
    (G.induce {x : V | G.connectedComponentMk x = C}).degree u = G.degree u.1 := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro w1 _ w2 _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hC : G.connectedComponentMk w = C :=
      (ConnectedComponent.eq.mpr hw.reachable.symm).trans u.2
    exact ⟨⟨w, hC⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩

private lemma connected_induce_component {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    (G.induce {x : V | G.connectedComponentMk x = C}).Connected := by
  have hne : Nonempty {x : V // G.connectedComponentMk x = C} := by
    obtain ⟨x, rfl⟩ := C.exists_rep
    exact ⟨⟨x, rfl⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) hne
  have hr : G.Reachable u.1 v.1 := ConnectedComponent.eq.mp (u.2.trans v.2.symm)
  obtain ⟨p⟩ := hr
  refine ⟨p.induce {x : V | G.connectedComponentMk x = C} (fun w hw => ?_)⟩
  have hrw : G.Reachable u.1 w := (p.takeUntil w hw).reachable
  exact (ConnectedComponent.eq.mpr hrw.symm).trans u.2

private lemma color_of_card_le_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≤ 5) :
    ∃ c : V → Fin 5, ∀ u v, u ≠ v → c u = c v →
      (if c u = 4 then (4 : ℕ∞) else (2 : ℕ∞)) < G.edist u v := by
  let e := Fintype.equivFin V
  refine ⟨fun v => ⟨(e v).1, lt_of_lt_of_le (e v).2 hcard⟩, fun u v hne hceq => ?_⟩
  exfalso
  apply hne
  apply e.injective
  ext
  have hv : (⟨(e u).1, lt_of_lt_of_le (e u).2 hcard⟩ : Fin 5).val =
      (⟨(e v).1, lt_of_lt_of_le (e v).2 hcard⟩ : Fin 5).val := congrArg Fin.val hceq
  exact hv

private lemma all_mem_of_closed_adj {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (S : Finset V) (hne : S.Nonempty) (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) :
    ∀ v : V, v ∈ S := by
  obtain ⟨u0, hu0⟩ := hne
  intro v
  obtain ⟨p⟩ := hconn u0 v
  have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
  exact hwalk p hu0

private lemma neighborFinset_eq_pair_of_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V}
    (hdeg : G.degree v ≤ 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hdeg)).symm

private lemma neighborFinset_eq_triple_of_deg_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c : V}
    (hdeg : G.degree v = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact le_of_eq hdeg)).symm

private lemma deg_le_two_of_other_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    {v u w : V} (hv : G.degree v = 3) (hu : G.Adj v u) (hw : G.Adj v w)
    (hu3 : G.degree u = 3) (hne : w ≠ u) : G.degree w ≤ 2 := by
  have hw3 : G.degree w ≠ 3 := by
    intro hw3
    have hsub : ({u, w} : Finset V) ⊆ (G.neighborFinset v).filter (fun x => G.degree x = 3) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact ⟨hu, hu3⟩
      · exact ⟨hw, hw3⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne.symm] at hc
    have hle := hsat1 v hv
    omega
  have := hdeg3 w
  omega

private lemma card_le_four_of_diamond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    {u v y1 y2 : V} (huv : G.Adj u v) (hu3 : G.degree u = 3) (hv3 : G.degree v = 3)
    (hy12 : y1 ≠ y2) (huy1 : G.Adj u y1) (hvy1 : G.Adj v y1)
    (huy2 : G.Adj u y2) (hvy2 : G.Adj v y2) : Fintype.card V ≤ 4 := by
  have hvy1_ne : y1 ≠ v := fun h => G.ne_of_adj hvy1 h.symm
  have hvy2_ne : y2 ≠ v := fun h => G.ne_of_adj hvy2 h.symm
  have huy1_ne : y1 ≠ u := fun h => G.ne_of_adj huy1 h.symm
  have huy2_ne : y2 ≠ u := fun h => G.ne_of_adj huy2 h.symm
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hnu : G.neighborFinset u = {v, y1, y2} :=
    neighborFinset_eq_triple_of_deg_eq_three G hu3 hvy1_ne.symm hvy2_ne.symm hy12 huv huy1 huy2
  have hnv : G.neighborFinset v = {u, y1, y2} :=
    neighborFinset_eq_triple_of_deg_eq_three G hv3 huy1_ne.symm huy2_ne.symm hy12 huv.symm hvy1 hvy2
  have hdy1 : G.degree y1 ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hu3 huv huy1 hv3 hvy1_ne
  have hdy2 : G.degree y2 ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hu3 huv huy2 hv3 hvy2_ne
  have hny1 : G.neighborFinset y1 = {u, v} :=
    neighborFinset_eq_pair_of_deg_le_two G hdy1 huv_ne huy1.symm hvy1.symm
  have hny2 : G.neighborFinset y2 = {u, v} :=
    neighborFinset_eq_pair_of_deg_le_two G hdy2 huv_ne huy2.symm hvy2.symm
  let S : Finset V := {u, v, y1, y2}
  have hall : ∀ x : V, x ∈ S := all_mem_of_closed_adj G hconn S ⟨u, by simp [S]⟩ (by
    intro x hx w hxw
    have hwm : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr hxw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hnu] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; tauto
    · rw [hnv] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; tauto
    · rw [hny1] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; tauto
    · rw [hny2] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; tauto)
  have hsub : (Finset.univ : Finset V) ⊆ S := fun x _ => hall x
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ] at hc
  have hS4 : S.card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    simp
  exact le_trans hc hS4

private lemma color_barbell {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (htri : ∀ v, G.degree v = 3 → ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v)
    {u v : V} (huv : G.Adj u v) (hu3 : G.degree u = 3) (hv3 : G.degree v = 3)
    (hnoc : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) :
    ∃ c : V → Fin 5, ∀ p q, p ≠ q → c p = c q →
      (if c p = 4 then (4 : ℕ∞) else (2 : ℕ∞)) < G.edist p q := by
  obtain ⟨x, y, hux, hxy, hyu⟩ := htri u hu3
  obtain ⟨a, b, hva, hab, hbv⟩ := htri v hv3
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hxv : x ≠ v := fun h => hnoc y ⟨hyu.symm, h ▸ hxy⟩
  have hyv : y ≠ v := fun h => hnoc x ⟨hux, h ▸ hxy.symm⟩
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have huy_ne : u ≠ y := G.ne_of_adj hyu.symm
  have hau : a ≠ u := fun h => hnoc b ⟨h ▸ hab, hbv.symm⟩
  have hbu : b ≠ u := fun h => hnoc a ⟨h ▸ hab.symm, hva⟩
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hva_ne : v ≠ a := G.ne_of_adj hva
  have hvb_ne : v ≠ b := G.ne_of_adj hbv.symm
  have hnu : G.neighborFinset u = {v, x, y} :=
    neighborFinset_eq_triple_of_deg_eq_three G hu3 hxv.symm hyv.symm hxy_ne huv hux hyu.symm
  have hnv : G.neighborFinset v = {u, a, b} :=
    neighborFinset_eq_triple_of_deg_eq_three G hv3 hau.symm hbu.symm hab_ne huv.symm hva hbv.symm
  have hdx : G.degree x ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hu3 huv hux hv3 hxv
  have hdy : G.degree y ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hu3 huv hyu.symm hv3 hyv
  have hda : G.degree a ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hv3 huv.symm hva hu3 hau
  have hdb : G.degree b ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hv3 huv.symm hbv.symm hu3 hbu
  have hnx : G.neighborFinset x = {u, y} :=
    neighborFinset_eq_pair_of_deg_le_two G hdx huy_ne hux.symm hxy
  have hny : G.neighborFinset y = {u, x} :=
    neighborFinset_eq_pair_of_deg_le_two G hdy hux_ne hyu hxy.symm
  have hna : G.neighborFinset a = {v, b} :=
    neighborFinset_eq_pair_of_deg_le_two G hda hvb_ne hva.symm hab
  have hnb : G.neighborFinset b = {v, a} :=
    neighborFinset_eq_pair_of_deg_le_two G hdb hva_ne hbv hab.symm
  have hxa : x ≠ a := fun h => hnoc x ⟨hux, h ▸ hva⟩
  have hxb : x ≠ b := fun h => hnoc x ⟨hux, h ▸ hbv.symm⟩
  have hya : y ≠ a := fun h => hnoc y ⟨hyu.symm, h ▸ hva⟩
  have hyb : y ≠ b := fun h => hnoc y ⟨hyu.symm, h ▸ hbv.symm⟩
  let S : Finset V := {u, x, y, v, a, b}
  have hall : ∀ w : V, w ∈ S := all_mem_of_closed_adj G hconn S ⟨u, by simp [S]⟩ (by
    intro w hw z hwz
    have hzm : z ∈ G.neighborFinset w := (mem_neighborFinset G w z).mpr hwz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hnx] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hny] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hnv] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hna] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hnb] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto)
  let c : V → Fin 5 := fun w =>
    if w = x then 0
    else if w = y then 1
    else if w = u then 2
    else if w = v then 3
    else if w = a then 0
    else 1
  refine ⟨c, fun p q hpq hceq => ?_⟩
  have hpm : p ∈ S := hall p
  have hqm : q ∈ S := hall q
  have hnb_mem : ∀ w z, G.Adj w z ↔ z ∈ G.neighborFinset w := fun w z => (mem_neighborFinset G w z).symm
  have h_xa_dist : (2 : ℕ∞) < G.edist x a := by
    refine two_lt_edist_of_no_short_path G hxa ?_ ?_
    · rw [hnb_mem, hnx]; simp [hau, hya.symm]
    · rintro w ⟨h1, h2⟩
      rw [hnb_mem, hnx] at h1
      rw [hnb_mem] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · rw [hnu] at h2; simp [hva_ne.symm, hxa.symm, hya.symm] at h2
      · rw [hny] at h2; simp [hau, hxa.symm] at h2
  have h_yb_dist : (2 : ℕ∞) < G.edist y b := by
    refine two_lt_edist_of_no_short_path G hyb ?_ ?_
    · rw [hnb_mem, hny]; simp [hbu, hxb.symm]
    · rintro w ⟨h1, h2⟩
      rw [hnb_mem, hny] at h1
      rw [hnb_mem] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · rw [hnu] at h2; simp [hvb_ne.symm, hxb.symm, hyb.symm] at h2
      · rw [hnx] at h2; simp [hbu, hyb.symm] at h2
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpm hqm
  rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [c, hux_ne, huy_ne, hau, hbu, huv_ne.symm, hxv.symm, hyv.symm, hxy_ne.symm,
      hab_ne.symm, hva_ne.symm, hvb_ne.symm, hxa.symm, hxb.symm, hya.symm,
      hyb.symm, ↓reduceIte] at hceq ⊢
  all_goals first | exact absurd rfl hpq | exact absurd hceq (by decide) | exact h_xa_dist | exact h_yb_dist | (rw [SimpleGraph.edist_comm]; exact h_xa_dist) | (rw [SimpleGraph.edist_comm]; exact h_yb_dist)

private lemma connected_deg_le_two_path_or_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ w : W, H.degree w ≤ 2) :
    (∃ e : Fin (Fintype.card W) ≃ W,
      ∀ i j : Fin (Fintype.card W),
        H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
    (∃ (_hm : 3 ≤ Fintype.card W) (e : Fin (Fintype.card W) ≃ W),
      ∀ i j : Fin (Fintype.card W),
        H.Adj (e i) (e j) ↔
          (i.val + 1) % Fintype.card W = j.val ∨ (j.val + 1) % Fintype.card W = i.val) := by
  let IsPath (L : List W) : Prop :=
    L ≠ [] ∧ L.Nodup ∧ ∀ i (hi : i + 1 < L.length), H.Adj (L[i]'(by omega)) (L[i + 1]'hi)
  have hP : ∃ k, ∃ L : List W, L.length = k ∧ IsPath L := by
    obtain ⟨w⟩ := hconn.nonempty
    exact ⟨1, [w], rfl, by simp, by simp, fun i hi => by simp at hi⟩
  have hB : ∀ k, (∃ L : List W, L.length = k ∧ IsPath L) → k ≤ Fintype.card W := by
    rintro k ⟨L, rfl, _, hnd, _⟩
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ L.toFinset
  classical
  let P : ℕ → Prop := fun k => ∃ L : List W, L.length = k ∧ IsPath L
  let m := Nat.findGreatest P (Fintype.card W)
  have hm_spec : P m := by
    obtain ⟨k0, hk0⟩ := hP
    exact Nat.findGreatest_spec (hB k0 hk0) hk0
  have hm_max : ∀ k, P k → k ≤ m := fun k hk => Nat.le_findGreatest (hB k hk) hk
  obtain ⟨L, hLlen, hLne, hLnd, hL_adj_consec⟩ := hm_spec
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  have hL_internal_nb : ∀ i (hi0 : 0 < i) (hi1 : i + 1 < L.length) (w : W),
      H.Adj (L[i]'(by omega)) w → w = L[i - 1]'(by omega) ∨ w = L[i + 1]'hi1 := by
    intro i hi0 hi1 w hw
    have h1 : H.Adj (L[i]'(by omega)) (L[i - 1]'(by omega)) := by
      have := hL_adj_consec (i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      simpa [heq] using this.symm
    have h2 : H.Adj (L[i]'(by omega)) (L[i + 1]'hi1) := hL_adj_consec i hi1
    have hne12 : L[i - 1]'(by omega) ≠ L[i + 1]'hi1 := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hLnd).mp heq
      omega
    have hsub : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W) ⊆
        H.neighborFinset (L[i]'(by omega)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hcard_eq : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W).card =
        (H.neighborFinset (L[i]'(by omega))).card := by
      have hc2 : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W).card = 2 :=
        Finset.card_pair hne12
      have hle : (H.neighborFinset (L[i]'(by omega))).card ≤ 2 := hdeg _
      have hge : 2 ≤ (H.neighborFinset (L[i]'(by omega))).card := by
        rw [← hc2]; exact Finset.card_le_card hsub
      omega
    have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hwm : w ∈ ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W) := by
      rw [heq_set, mem_neighborFinset]; exact hw
    simpa using hwm
  have hL_closed : ∀ u ∈ L, ∀ w, H.Adj u w → w ∈ L := by
    intro u hu w hw
    by_contra hwn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0
      have hP' : P (L.length + 1) := by
        refine ⟨w :: L, by simp, by simp, List.nodup_cons.mpr ⟨hwn, hLnd⟩, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using hw.symm
        | succ j' =>
          simp only [List.length_cons] at hj
          simpa using hL_adj_consec j' (by omega)
      have := hm_max (L.length + 1) hP'
      omega
    · by_cases hi1 : i + 1 = L.length
      · have hP' : P (L.length + 1) := by
          refine ⟨L ++ [w], by simp, by simp, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hLnd, List.nodup_singleton w, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun h => hwn (h ▸ hx)⟩
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hj1 : j + 1 < L.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]
              exact hL_adj_consec j hj1
            · have hjeq : j = i := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hidx : j + 1 - L.length = 0 := by omega
              simp only [hidx, List.getElem_singleton]
              convert hw using 2
        have := hm_max (L.length + 1) hP'
        omega
      · rcases hL_internal_nb i (by omega) (by omega) w hw with rfl | rfl
        · exact hwn (List.getElem_mem _)
        · exact hwn (List.getElem_mem _)
  have hL_all : ∀ w : W, w ∈ L := by
    intro w
    obtain ⟨p⟩ := hconn (L[0]'hLpos) w
    have : ∀ {a b : W} (q : H.Walk a b), a ∈ L → b ∈ L := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hL_closed _ ha _ hadj)
    exact this p (List.getElem_mem hLpos)
  have hm_eq : L.length = Fintype.card W := by
    have hset : L.toFinset = Finset.univ := by
      ext w; simp [hL_all w]
    rw [← Finset.card_univ, ← hset, List.toFinset_card_of_nodup hLnd]
  let e : Fin (Fintype.card W) ≃ W :=
    { toFun := fun i => L[i.val]'(by omega)
      invFun := fun w => ⟨L.idxOf w, by rw [← hm_eq]; exact List.idxOf_lt_length_of_mem (hL_all w)⟩
      left_inv := fun i => by
        ext; simp [List.Nodup.idxOf_getElem hLnd]
      right_inv := fun w => by
        simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem (hL_all w))] }
  have he_apply : ∀ i : Fin (Fintype.card W), e i = L[i.val]'(by omega) := fun _ => rfl
  by_cases hcyc : 3 ≤ Fintype.card W ∧ H.Adj (e ⟨0, by omega⟩) (e ⟨Fintype.card W - 1, by omega⟩)
  · right
    refine ⟨hcyc.1, e, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne_ij : i ≠ j := fun h => H.ne_of_adj hadj (congrArg e h)
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · left; rw [hi0, hj1]; exact Nat.mod_eq_of_lt (by omega)
        · by_cases hjm : j.val = Fintype.card W - 1
          · right; rw [hjm]; have : Fintype.card W - 1 + 1 = Fintype.card W := by omega
            simp [this, hi0]
          · exfalso
            have hj0 : j.val ≠ 0 := fun h => hne_ij (Fin.ext (hi0.trans h.symm))
            have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
            rcases this with h | h
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      · by_cases him : i.val + 1 = L.length
        · by_cases hj0 : j.val = 0
          · left; have : i.val + 1 = Fintype.card W := by omega
            simp [this, hj0]
          · by_cases hjm : j.val + 1 = i.val
            · right; rw [Nat.mod_eq_of_lt (by omega)]; exact hjm
            · exfalso
              have hj_ne : j.val ≠ i.val := fun h => hne_ij (Fin.ext h.symm)
              have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
              rcases this with h | h
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        · have := hL_internal_nb i.val (by omega) (by omega) (e j) hadj
          rcases this with h | h
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h
            right; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h
            left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (h | h)
      · by_cases hi : i.val + 1 = Fintype.card W
        · have hj0 : j.val = 0 := by simpa [hi] using h.symm
          have hi' : i = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hj0)
          convert hcyc.2.symm using 2
        · have hj : j.val = i.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
          rw [he_apply, he_apply]
          have := hL_adj_consec i.val (by omega)
          convert this using 2
      · by_cases hj : j.val + 1 = Fintype.card W
        · have hi0 : i.val = 0 := by simpa [hj] using h.symm
          have hj' : j = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hi0)
          exact (congrArg (fun a => H.Adj (e a) (e j)) hi').mpr
            ((congrArg (fun b => H.Adj (e ⟨0, by omega⟩) (e b)) hj').mpr hcyc.2)
        · have hi : i.val = j.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
          rw [he_apply, he_apply]
          have := (hL_adj_consec j.val (by omega)).symm
          convert this using 2
  · left
    refine ⟨e, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne_ij : i ≠ j := fun h => H.ne_of_adj hadj (congrArg e h)
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · left; omega
        · exfalso
          have hj0 : j.val ≠ 0 := fun h => hne_ij (Fin.ext (hi0.trans h.symm))
          by_cases hjm : j.val + 1 = L.length
          · apply hcyc
            refine ⟨by omega, ?_⟩
            have hi' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hi0)
            have hj' : j = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [← hi', ← hj']
          · have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
            rcases this with h | h
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      · by_cases him : i.val + 1 = L.length
        · by_cases hjm : j.val + 1 = i.val
          · right; exact hjm
          · exfalso
            have hj_ne : j.val ≠ i.val := fun h => hne_ij (Fin.ext h.symm)
            by_cases hj0 : j.val = 0
            · apply hcyc
              refine ⟨by omega, ?_⟩
              have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hj0)
              have hi' : i = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← hj', ← hi']; exact hadj.symm
            · have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
              rcases this with h | h
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        · have := hL_internal_nb i.val (by omega) (by omega) (e j) hadj
          rcases this with h | h
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h; right; omega
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h; left; omega
    · rintro (h | h)
      · rw [he_apply, he_apply]
        have := hL_adj_consec i.val (by omega)
        convert this using 2
        exact h.symm
      · rw [he_apply, he_apply]
        have := (hL_adj_consec j.val (by omega)).symm
        convert this using 2
        exact h.symm


private def isInlineApex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  G.degree y = 2 ∧ ∃ u v, u ≠ v ∧ G.Adj y u ∧ G.Adj y v ∧ G.Adj u v ∧
    G.degree u = 3 ∧ G.degree v = 3

private def isLeafApex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  G.degree y = 2 ∧ ∃ v x, G.Adj y v ∧ G.Adj y x ∧ G.Adj v x ∧
    G.degree v = 3 ∧ G.degree x = 2

private def isApex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  isInlineApex G y ∨ isLeafApex G y

private lemma not_apex_of_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = 3) :
    ¬ isApex G v := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

private lemma not_inline_and_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {y : V} :
    ¬ (isInlineApex G y ∧ isLeafApex G y) := by
  rintro ⟨⟨hdy, u, v, huv, hyu, hyv, _, hu3, hv3⟩, ⟨_, w, x, hyw, hyx, hwx, _, hx2⟩⟩
  have hny : G.neighborFinset y = {u, v} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy) huv hyu hyv
  have hxm : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr hyx
  rw [hny] at hxm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with rfl | rfl <;> omega

private lemma inline_unique_of_shared_nb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    {y1 y2 w : V} (h1 : isInlineApex G y1) (h2 : isInlineApex G y2)
    (hw1 : G.Adj y1 w) (hw2 : G.Adj y2 w) : y1 = y2 := by
  rcases h1 with ⟨hd1, u1, v1, hne1, hy1u1, hy1v1, hu1v1, hdu1, hdv1⟩
  rcases h2 with ⟨hd2, u2, v2, hne2, hy2u2, hy2v2, hu2v2, hdu2, hdv2⟩
  have hn1 : G.neighborFinset y1 = {u1, v1} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hd1) hne1 hy1u1 hy1v1
  have hn2 : G.neighborFinset y2 = {u2, v2} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hd2) hne2 hy2u2 hy2v2
  have hw1m : w ∈ ({u1, v1} : Finset V) := by rw [← hn1, mem_neighborFinset]; exact hw1
  have hw2m : w ∈ ({u2, v2} : Finset V) := by rw [← hn2, mem_neighborFinset]; exact hw2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw1m hw2m
  have hdeg3_uniq : ∀ a b c : V, G.degree a = 3 → G.Adj a b → G.Adj a c →
      G.degree b = 3 → G.degree c = 3 → b = c := by
    intro a b c ha hab hac hb hc
    by_contra hbc
    have hsub : ({b, c} : Finset V) ⊆ (G.neighborFinset a).filter (fun z => G.degree z = 3) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter, mem_neighborFinset]
      rcases hz with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hbc] at hle
    have := hsat1 a ha
    omega
  rcases hw1m with hw1e | hw1e <;> rcases hw2m with hw2e | hw2e
  · have h_eq : u2 = u1 := hw2e.symm.trans hw1e; subst h_eq
    have : v1 = v2 := hdeg3_uniq u2 v1 v2 hdu1 hu1v1 hu2v2 hdv1 hdv2
    subst this; exact hnodiam u2 v1 hu1v1 hdu1 hdv1 y1 y2 hy1u1.symm hy1v1.symm hy2u2.symm hy2v2.symm
  · have h_eq : v2 = u1 := hw2e.symm.trans hw1e; subst h_eq
    have : v1 = u2 := hdeg3_uniq v2 v1 u2 hdu1 hu1v1 hu2v2.symm hdv1 hdu2
    subst this; exact hnodiam v2 v1 hu1v1 hdu1 hdv1 y1 y2 hy1u1.symm hy1v1.symm hy2v2.symm hy2u2.symm
  · have h_eq : u2 = v1 := hw2e.symm.trans hw1e; subst h_eq
    have : u1 = v2 := hdeg3_uniq u2 u1 v2 hdv1 hu1v1.symm hu2v2 hdu1 hdv2
    subst this; exact hnodiam u1 u2 hu1v1 hdu1 hdv1 y1 y2 hy1u1.symm hy1v1.symm hy2v2.symm hy2u2.symm
  · have h_eq : v2 = v1 := hw2e.symm.trans hw1e; subst h_eq
    have : u1 = u2 := hdeg3_uniq v2 u1 u2 hdv1 hu1v1.symm hu2v2.symm hdu1 hdu2
    subst this; exact hnodiam u1 v2 hu1v1 hdu1 hdv1 y1 y2 hy1u1.symm hy1v1.symm hy2u2.symm hy2v2.symm

private lemma leaf_partner_info {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → ∃ w, G.Adj u w ∧ G.Adj v w)
    {y v x : V} (hdy : G.degree y = 2) (hyv : G.Adj y v) (hyx : G.Adj y x) (hvx : G.Adj v x)
    (hv3 : G.degree v = 3) (hx2 : G.degree x = 2) :
    G.neighborFinset y = {v, x} ∧ G.neighborFinset x = {v, y} ∧ isLeafApex G x ∧
    ∀ z, G.Adj v z → z ≠ x → z ≠ y → G.degree z ≤ 2 ∧ ¬ isApex G z := by
  have hvx_ne : v ≠ x := G.ne_of_adj hvx
  have hvy_ne : v ≠ y := G.ne_of_adj hyv.symm
  have hny : G.neighborFinset y = {v, x} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy) hvx_ne hyv hyx
  have hnx : G.neighborFinset x = {v, y} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hx2) hvy_ne hvx.symm hyx.symm
  have hxleaf : isLeafApex G x := ⟨hx2, v, y, hvx.symm, hyx.symm, hyv.symm, hv3, hdy⟩
  refine ⟨hny, hnx, hxleaf, fun z hvz hzx hzy => ?_⟩
  have hnv : G.neighborFinset v = {x, y, z} :=
    neighborFinset_eq_triple_of_deg_eq_three G hv3 (G.ne_of_adj hyx).symm hzx.symm hzy.symm hvx hyv.symm hvz
  have hdz2 : G.degree z ≤ 2 := by
    have hdz3 : G.degree z ≠ 3 := by
      intro hz3
      obtain ⟨w, hvw, hzw⟩ := hnobarb v z hvz hv3 hz3
      have hwm : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
      rw [hnv] at hwm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
      rcases hwm with hwe | hwe | hwe
      · rw [hwe] at hzw
        have hzm : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hzw.symm
        rw [hnx] at hzm; simp [(G.ne_of_adj hvz).symm, hzy] at hzm
      · rw [hwe] at hzw
        have hzm : z ∈ G.neighborFinset y := (mem_neighborFinset G y z).mpr hzw.symm
        rw [hny] at hzm; simp [(G.ne_of_adj hvz).symm, hzx] at hzm
      · rw [hwe] at hzw; exact G.ne_of_adj hzw rfl
    have := hdeg3 z; omega
  have hznap : ¬ isApex G z := by
    rintro (⟨hdz, a, b, hab, hza, hzb, hab_adj, ha3, hb3⟩ | ⟨hdz, w, t, hzw, hzt, hwt, hw3, ht2⟩)
    · have hnz : G.neighborFinset z = {a, b} :=
        neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdz) hab hza hzb
      have hvm : v ∈ ({a, b} : Finset V) := by rw [← hnz, mem_neighborFinset]; exact hvz.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with hve | hve
      · rw [← hve] at hab_adj
        have hbm : b ∈ G.neighborFinset v := (mem_neighborFinset G v b).mpr hab_adj
        rw [hnv] at hbm; simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
        rcases hbm with rfl | rfl | rfl <;> omega
      · rw [← hve] at hab_adj
        have ham : a ∈ G.neighborFinset v := (mem_neighborFinset G v a).mpr hab_adj.symm
        rw [hnv] at ham; simp only [Finset.mem_insert, Finset.mem_singleton] at ham
        rcases ham with rfl | rfl | rfl <;> omega
    · have hnz : G.neighborFinset z = {w, t} :=
        neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdz) (G.ne_of_adj hwt) hzw hzt
      have hvm : v ∈ ({w, t} : Finset V) := by rw [← hnz, mem_neighborFinset]; exact hvz.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with hve | hve
      · rw [← hve] at hwt
        have htm : t ∈ G.neighborFinset v := (mem_neighborFinset G v t).mpr hwt
        rw [hnv] at htm; simp only [Finset.mem_insert, Finset.mem_singleton] at htm
        rcases htm with hte | hte | hte
        · rw [hte] at hzt
          have hzm : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hzt.symm
          rw [hnx] at hzm; simp [(G.ne_of_adj hvz).symm, hzy] at hzm
        · rw [hte] at hzt
          have hzm : z ∈ G.neighborFinset y := (mem_neighborFinset G y z).mpr hzt.symm
          rw [hny] at hzm; simp [(G.ne_of_adj hvz).symm, hzx] at hzm
        · rw [hte] at hzt; exact G.ne_of_adj hzt rfl
      · rw [hve] at hv3; omega
  exact ⟨hdz2, hznap⟩

private lemma spine_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (htri : ∀ v, G.degree v = 3 → ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    (v : {x : V // ¬ isApex G x}) :
    (G.induce {x : V | ¬ isApex G x}).degree v ≤ 2 := by
  classical
  let H := G.induce {x : V | ¬ isApex G x}
  have hle_filter : H.degree v ≤ ((G.neighborFinset v.1).filter (fun w => ¬ isApex G w)).card := by
    rw [SimpleGraph.degree]
    refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, mem_neighborFinset] at hw
      rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset]
      exact ⟨hw, w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
  by_cases hv3 : G.degree v.1 = 3
  · obtain ⟨x, y, hvx, hxy, hyv⟩ := htri v.1 hv3
    have hdx_or : G.degree x = 3 ∨ G.degree y = 3 ∨ (G.degree x ≤ 2 ∧ G.degree y ≤ 2) := by
      have hx := hdeg3 x; have hy := hdeg3 y; omega
    have hsub_deg : ∀ a, G.Adj v.1 a → isApex G a →
        ((G.neighborFinset v.1).filter (fun w => ¬ isApex G w)).card ≤ 2 := by
      intro a hva hap
      have hss : (G.neighborFinset v.1).filter (fun w => ¬ isApex G w) ⊂ G.neighborFinset v.1 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have ham : a ∈ G.neighborFinset v.1 := (mem_neighborFinset G v.1 a).mpr hva
        rw [← heq, Finset.mem_filter] at ham
        exact ham.2 hap
      have hlt := Finset.card_lt_card hss
      rw [← SimpleGraph.degree, hv3] at hlt
      omega
    rcases hdx_or with hx3 | hy3 | ⟨hx2, hy2⟩
    · have hdy2 : G.degree y ≤ 2 :=
        deg_le_two_of_other_deg_three G hdeg3 hsat1 hv3 hvx hyv.symm hx3 (G.ne_of_adj hxy).symm
      have hdy_eq : G.degree y = 2 := by
        have hny := neighborFinset_eq_pair_of_deg_le_two G hdy2 (G.ne_of_adj hvx) hyv hxy.symm
        rw [SimpleGraph.degree, hny, Finset.card_pair (G.ne_of_adj hvx)]
      have hyap : isApex G y := Or.inl ⟨hdy_eq, v.1, x, G.ne_of_adj hvx, hyv, hxy.symm, hvx, hv3, hx3⟩
      exact le_trans hle_filter (hsub_deg y hyv.symm hyap)
    · have hdx2 : G.degree x ≤ 2 :=
        deg_le_two_of_other_deg_three G hdeg3 hsat1 hv3 hyv.symm hvx hy3 (G.ne_of_adj hxy)
      have hdx_eq : G.degree x = 2 := by
        have hnx := neighborFinset_eq_pair_of_deg_le_two G hdx2 (G.ne_of_adj hyv.symm) hvx.symm hxy
        rw [SimpleGraph.degree, hnx, Finset.card_pair (G.ne_of_adj hyv.symm)]
      have hxap : isApex G x := Or.inl ⟨hdx_eq, v.1, y, G.ne_of_adj hyv.symm, hvx.symm, hxy, hyv.symm, hv3, hy3⟩
      exact le_trans hle_filter (hsub_deg x hvx hxap)
    · have hdx_eq : G.degree x = 2 := by
        have hnx := neighborFinset_eq_pair_of_deg_le_two G hx2 (G.ne_of_adj hyv.symm) hvx.symm hxy
        rw [SimpleGraph.degree, hnx, Finset.card_pair (G.ne_of_adj hyv.symm)]
      have hdy_eq : G.degree y = 2 := by
        have hny := neighborFinset_eq_pair_of_deg_le_two G hy2 (G.ne_of_adj hvx) hyv hxy.symm
        rw [SimpleGraph.degree, hny, Finset.card_pair (G.ne_of_adj hvx)]
      have hxap : isApex G x := Or.inr ⟨hdx_eq, v.1, y, hvx.symm, hxy, hyv.symm, hv3, hdy_eq⟩
      exact le_trans hle_filter (hsub_deg x hvx hxap)
  · have hv2 : G.degree v.1 ≤ 2 := by have := hdeg3 v.1; omega
    exact le_trans hle_filter (le_trans (Finset.card_filter_le _ _) hv2)

private lemma spine_deg_le_one_of_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → ∃ w, G.Adj u w ∧ G.Adj v w)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    {y v x : V} (hdy : G.degree y = 2) (hyv : G.Adj y v) (hyx : G.Adj y x) (hvx : G.Adj v x)
    (hv3 : G.degree v = 3) (hx2 : G.degree x = 2)
    (hvsp : ¬ isApex G v) :
    (G.induce {w : V | ¬ isApex G w}).degree ⟨v, hvsp⟩ ≤ 1 := by
  classical
  let H := G.induce {w : V | ¬ isApex G w}
  have hle : H.degree ⟨v, hvsp⟩ ≤ ((G.neighborFinset v).filter (fun w => ¬ isApex G w)).card := by
    rw [SimpleGraph.degree]
    refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, mem_neighborFinset] at hw
      rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset]
      exact ⟨hw, w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
  have ⟨_, _, hxleaf, _⟩ := leaf_partner_info G hdeg3 hnobarb hdy hyv hyx hvx hv3 hx2
  have hyleaf : isLeafApex G y := ⟨hdy, v, x, hyv, hyx, hvx, hv3, hx2⟩
  have hsub : (G.neighborFinset v).filter (fun w => ¬ isApex G w) ⊆
      (G.neighborFinset v) \ {x, y} := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hw.1, ?_⟩
    rintro (rfl | rfl)
    · exact hw.2 (Or.inr hxleaf)
    · exact hw.2 (Or.inr hyleaf)
  have hxy_sub : ({x, y} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact hvx
    · exact hyv.symm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hxy_sub, ← SimpleGraph.degree, hv3, Finset.card_pair (G.ne_of_adj hyx).symm] at hc
  dsimp only [H] at hle
  omega

private lemma spine_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.induce {x : V | ¬ isApex G x}).Connected := by
  classical
  let H := G.induce {x : V | ¬ isApex G x}
  have hne : Nonempty {x : V // ¬ isApex G x} := by
    obtain ⟨v0⟩ := hconn.nonempty
    by_cases hv0 : isApex G v0
    · rcases hv0 with ⟨_, u, _, _, _, _, _, hu3, _⟩ | ⟨_, u, _, _, _, _, hu3, _⟩
      · exact ⟨⟨u, not_apex_of_deg_three G hu3⟩⟩
      · exact ⟨⟨u, not_apex_of_deg_three G hu3⟩⟩
    · exact ⟨⟨v0, hv0⟩⟩
  have hrep_ex : ∀ w : V, ∃ r : {x : V // ¬ isApex G x},
      (¬ isApex G w → r.1 = w) ∧
      (∀ u, G.Adj w u → ¬ isApex G u → r.1 = u ∨ G.Adj r.1 u) ∧
      (isLeafApex G w → G.Adj w r.1 ∧ G.degree r.1 = 3) := by
    intro w
    by_cases hw : isApex G w
    · rcases hw with ⟨hdw, u, v, huv, hwu, hwv, huv_adj, hu3, hv3⟩ | ⟨hdw, v, x, hwv, hwx, hvx, hv3, hx2⟩
      · refine ⟨⟨u, not_apex_of_deg_three G hu3⟩, fun h => absurd (Or.inl ⟨hdw, u, v, huv, hwu, hwv, huv_adj, hu3, hv3⟩) h, ?_, ?_⟩
        · intro z hwz _
          have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) huv hwu hwv
          have hzm : z ∈ ({u, v} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
          rcases hzm with rfl | rfl
          · left; rfl
          · right; exact huv_adj
        · intro hleaf
          exact absurd ⟨⟨hdw, u, v, huv, hwu, hwv, huv_adj, hu3, hv3⟩, hleaf⟩ (not_inline_and_leaf G)
      · refine ⟨⟨v, not_apex_of_deg_three G hv3⟩, fun h => absurd (Or.inr ⟨hdw, v, x, hwv, hwx, hvx, hv3, hx2⟩) h, ?_, ?_⟩
        · intro z hwz hzsp
          have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj hvx) hwv hwx
          have hzm : z ∈ ({v, x} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
          rcases hzm with rfl | rfl
          · left; rfl
          · exfalso; exact hzsp (Or.inr ⟨hx2, v, w, hvx.symm, hwx.symm, hwv.symm, hv3, hdw⟩)
        · intro _; exact ⟨hwv, hv3⟩
    · refine ⟨⟨w, hw⟩, fun _ => rfl, fun u hwu _ => Or.inr hwu, fun h => absurd (Or.inr h) hw⟩
  choose rep hrep_sp hrep_adj hrep_leaf using hrep_ex
  have hedge : ∀ a b : V, G.Adj a b → H.Reachable (rep a) (rep b) := by
    intro a b hab
    by_cases ha : isApex G a
    · by_cases hb : isApex G b
      · rcases ha with ⟨hda, u, v, huv, hau, hav, _, hu3, hv3⟩ | ⟨hda, v, x, hav, hax, hvx, hv3, hx2⟩
        · exfalso
          have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hda) huv hau hav
          have hbm : b ∈ ({u, v} : Finset V) := by rw [← hna, mem_neighborFinset]; exact hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
          rcases hbm with rfl | rfl
          · exact not_apex_of_deg_three G hu3 hb
          · exact not_apex_of_deg_three G hv3 hb
        · have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hda) (G.ne_of_adj hvx) hav hax
          have hbm : b ∈ ({v, x} : Finset V) := by rw [← hna, mem_neighborFinset]; exact hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
          rcases hbm with rfl | rfl
          · exact absurd hb (not_apex_of_deg_three G hv3)
          · have hleaf_a : isLeafApex G a := ⟨hda, v, b, hav, hax, hvx, hv3, hx2⟩
            have hleaf_b : isLeafApex G b := ⟨hx2, v, a, hvx.symm, hax.symm, hav.symm, hv3, hda⟩
            have h1 := hrep_leaf a hleaf_a
            have h2 := hrep_leaf b hleaf_b
            have hra_eq : (rep a).1 = v := by
              have hm : (rep a).1 ∈ ({v, b} : Finset V) := by rw [← hna, mem_neighborFinset]; exact h1.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h
              · exact h
              · exfalso; rw [h] at h1; omega
            have hnb := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hx2) (G.ne_of_adj hav.symm) hvx.symm hax.symm
            have hrb_eq : (rep b).1 = v := by
              have hm : (rep b).1 ∈ ({v, a} : Finset V) := by rw [← hnb, mem_neighborFinset]; exact h2.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h
              · exact h
              · exfalso; rw [h] at h2; omega
            have : rep a = rep b := Subtype.ext (hra_eq.trans hrb_eq.symm)
            rw [this]
      · have hrb : (rep b).1 = b := hrep_sp b hb
        rcases hrep_adj a b hab hb with h | h
        · have : rep a = rep b := Subtype.ext (h.trans hrb.symm); rw [this]
        · exact SimpleGraph.Adj.reachable (show H.Adj (rep a) (rep b) by change G.Adj (rep a).1 (rep b).1; rw [hrb]; exact h)
    · by_cases hb : isApex G b
      · have hra : (rep a).1 = a := hrep_sp a ha
        rcases hrep_adj b a hab.symm ha with h | h
        · have : rep a = rep b := Subtype.ext (hra.trans h.symm); rw [this]
        · exact (SimpleGraph.Adj.reachable (show H.Adj (rep b) (rep a) by change G.Adj (rep b).1 (rep a).1; rw [hra]; exact h)).symm
      · have hra : (rep a).1 = a := hrep_sp a ha
        have hrb : (rep b).1 = b := hrep_sp b hb
        exact SimpleGraph.Adj.reachable (show H.Adj (rep a) (rep b) by change G.Adj (rep a).1 (rep b).1; rw [hra, hrb]; exact hab)
  refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) hne
  obtain ⟨p⟩ := hconn u.1 v.1
  have hwalk : ∀ {a b : V} (q : G.Walk a b), H.Reachable (rep a) (rep b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  have hu : rep u.1 = u := Subtype.ext (hrep_sp u.1 u.2)
  have hv : rep v.1 = v := Subtype.ext (hrep_sp v.1 v.2)
  rw [← hu, ← hv]
  exact hwalk p

private lemma no_short_path_spine_spine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : {x : V // ¬ isApex G x}} (hne : u ≠ v)
    (hnadj : ¬ (G.induce {x : V | ¬ isApex G x}).Adj u v)
    (hn2 : ∀ w : {x : V // ¬ isApex G x},
      ¬ ((G.induce {x : V | ¬ isApex G x}).Adj u w ∧ (G.induce {x : V | ¬ isApex G x}).Adj w v)) :
    (2 : ℕ∞) < G.edist u.1 v.1 := by
  refine two_lt_edist_of_no_short_path G (fun h => hne (Subtype.ext h)) hnadj ?_
  rintro w ⟨huw, hwv⟩
  by_cases hw : isApex G w
  · rcases hw with ⟨hdw, a, b, hab, hwa, hwb, hab_adj, _, _⟩ | ⟨hdw, a, x, hwa, hwx, hax, ha3, hx2⟩
    · have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) hab hwa hwb
      have hum : u.1 ∈ ({a, b} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact huw.symm
      have hvm : v.1 ∈ ({a, b} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hum hvm
      rcases hum with hu | hu <;> rcases hvm with hv | hv
      · exact hne (Subtype.ext (hu.trans hv.symm))
      · exact hnadj (show G.Adj u.1 v.1 by rw [hu, hv]; exact hab_adj)
      · exact hnadj (show G.Adj u.1 v.1 by rw [hu, hv]; exact hab_adj.symm)
      · exact hne (Subtype.ext (hu.trans hv.symm))
    · have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj hax) hwa hwx
      have hxap : isApex G x := Or.inr ⟨hx2, a, w, hax.symm, hwx.symm, hwa.symm, ha3, hdw⟩
      have hum : u.1 ∈ ({a, x} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact huw.symm
      have hvm : v.1 ∈ ({a, x} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hum hvm
      rcases hum with hu | hu <;> rcases hvm with hv | hv
      · exact hne (Subtype.ext (hu.trans hv.symm))
      · exact v.2 (hv ▸ hxap)
      · exact u.2 (hu ▸ hxap)
      · exact u.2 (hu ▸ hxap)
  · exact hn2 ⟨w, hw⟩ ⟨huw, hwv⟩

private lemma no_short_path_inline_inline {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    {y1 y2 : V} (hne : y1 ≠ y2) (h1 : isInlineApex G y1) (h2 : isInlineApex G y2) :
    (2 : ℕ∞) < G.edist y1 y2 := by
  refine two_lt_edist_of_no_short_path G hne ?_ ?_
  · intro hadj
    rcases h1 with ⟨hd1, u1, v1, hne1, hy1u1, hy1v1, _, hdu1, hdv1⟩
    have hn1 := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hd1) hne1 hy1u1 hy1v1
    have hm : y2 ∈ ({u1, v1} : Finset V) := by rw [← hn1, mem_neighborFinset]; exact hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hd2 := h2.1
    rcases hm with rfl | rfl <;> omega
  · rintro w ⟨h1w, h2w⟩
    exact hne (inline_unique_of_shared_nb G hsat1 hnodiam h1 h2 h1w h2w.symm)

private lemma no_short_path_inline_spine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {y : V} {u v z : {x : V // ¬ isApex G x}}
    (hdy : G.degree y = 2) (huv : u ≠ v) (hyu : G.Adj y u.1) (hyv : G.Adj y v.1)
    (hyap : isApex G y)
    (hzu : z ≠ u) (hzv : z ≠ v)
    (hnau : ¬ G.Adj u.1 z.1) (hnav : ¬ G.Adj v.1 z.1) :
    (2 : ℕ∞) < G.edist y z.1 := by
  have hny := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy) (fun h => huv (Subtype.ext h)) hyu hyv
  refine two_lt_edist_of_no_short_path G (fun h => z.2 (h ▸ hyap)) ?_ ?_
  · intro hadj
    have hm : z.1 ∈ ({u.1, v.1} : Finset V) := by rw [← hny, mem_neighborFinset]; exact hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hzu (Subtype.ext h)
    · exact hzv (Subtype.ext h)
  · rintro w ⟨hyw, hwz⟩
    have hm : w ∈ ({u.1, v.1} : Finset V) := by rw [← hny, mem_neighborFinset]; exact hyw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hnau hwz
    · exact hnav hwz

private lemma color_connected_of_spine_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hcard5 : 5 < Fintype.card V)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    (hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → ∃ w, G.Adj u w ∧ G.Adj v w)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    {m : ℕ} (e : Fin m ≃ {x : V // ¬ isApex G x})
    (hpath : ∀ i j : Fin m,
      (G.induce {x : V | ¬ isApex G x}).Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ c : V → Fin 5, ∀ p q, p ≠ q → c p = c q →
      (if c p = 4 then (4 : ℕ∞) else (2 : ℕ∞)) < G.edist p q := by
  classical
  let H := G.induce {x : V | ¬ isApex G x}
  have hm3 : 3 ≤ m := by
    by_contra hm_lt
    push Not at hm_lt
    have hall_sub : ∀ w : V, w ∈ (Finset.univ : Finset (Fin m)).image (fun i => (e i).1) ∨
        ∃ i : Fin m, w ∈ G.neighborFinset (e i).1 := by
      intro w
      by_cases hw : isApex G w
      · right
        rcases hw with ⟨_, u, _, _, hwu, _, _, hu3, _⟩ | ⟨_, u, _, hwu, _, _, hu3, _⟩
        · refine ⟨e.symm ⟨u, not_apex_of_deg_three G hu3⟩, ?_⟩
          rw [Equiv.apply_symm_apply, mem_neighborFinset]; exact hwu.symm
        · refine ⟨e.symm ⟨u, not_apex_of_deg_three G hu3⟩, ?_⟩
          rw [Equiv.apply_symm_apply, mem_neighborFinset]; exact hwu.symm
      · left
        exact Finset.mem_image.mpr ⟨e.symm ⟨w, hw⟩, Finset.mem_univ _, by simp⟩
    interval_cases m
    · have : Fintype.card V = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun w => ?_⟩
        rcases hall_sub w with h | ⟨i, _⟩
        · simp at h
        · exact Fin.elim0 i
      omega
    · let v0 := (e ⟨0, by omega⟩).1
      have hsub : (Finset.univ : Finset V) ⊆ insert v0 (G.neighborFinset v0) := by
        intro w _
        rcases hall_sub w with h | ⟨i, hi⟩
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at h
          obtain ⟨i, rfl⟩ := h
          have : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
          rw [this]; exact Finset.mem_insert_self _ _
        · have : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
          rw [this] at hi; exact Finset.mem_insert_of_mem hi
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ] at hc
      have h1 := Finset.card_insert_le v0 (G.neighborFinset v0)
      have h2 := hdeg3 v0
      rw [SimpleGraph.degree] at h2
      omega
    · let v0 := (e ⟨0, by omega⟩).1
      let v1 := (e ⟨1, by omega⟩).1
      have h01 : G.Adj v0 v1 := (hpath ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)
      have hsub : (Finset.univ : Finset V) ⊆
          ({v0, v1} : Finset V) ∪ (G.neighborFinset v0 \ {v1}) ∪ (G.neighborFinset v1 \ {v0}) := by
        intro w _
        by_cases hw0 : w = v0
        · rw [hw0]; simp
        · by_cases hw1 : w = v1
          · rw [hw1]; simp
          · rcases hall_sub w with h | ⟨i, hi⟩
            · simp only [Finset.mem_image, Finset.mem_univ, true_and] at h
              obtain ⟨i, rfl⟩ := h
              fin_cases i
              · exact absurd rfl hw0
              · exact absurd rfl hw1
            · fin_cases i
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, by simp [hw1]⟩))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, by simp [hw0]⟩)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ] at hc
      have hv1m : ({v1} : Finset V) ⊆ G.neighborFinset v0 := by
        intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; rw [mem_neighborFinset]; exact h01
      have hv0m : ({v0} : Finset V) ⊆ G.neighborFinset v1 := by
        intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; rw [mem_neighborFinset]; exact h01.symm
      have hd0_le := hdeg3 v0
      have hd1_le := hdeg3 v1
      by_cases hboth3 : G.degree v0 = 3 ∧ G.degree v1 = 3
      · obtain ⟨w, hw0, hw1⟩ := hnobarb v0 v1 h01 hboth3.1 hboth3.2
        have hw_inter : w ∈ (G.neighborFinset v0 \ {v1}) ∩ (G.neighborFinset v1 \ {v0}) := by
          rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_singleton,
            mem_neighborFinset, mem_neighborFinset]
          exact ⟨⟨hw0, (G.ne_of_adj hw1).symm⟩, ⟨hw1, (G.ne_of_adj hw0).symm⟩⟩
        have hinter_pos : 1 ≤ ((G.neighborFinset v0 \ {v1}) ∩ (G.neighborFinset v1 \ {v0})).card :=
          Finset.card_pos.mpr ⟨w, hw_inter⟩
        have hu1 := Finset.card_union_add_card_inter (G.neighborFinset v0 \ {v1}) (G.neighborFinset v1 \ {v0})
        have hsub2 : ({v0, v1} : Finset V) ∪ (G.neighborFinset v0 \ {v1}) ∪ (G.neighborFinset v1 \ {v0}) =
            ({v0, v1} : Finset V) ∪ ((G.neighborFinset v0 \ {v1}) ∪ (G.neighborFinset v1 \ {v0})) :=
          Finset.union_assoc _ _ _
        rw [hsub2] at hc
        have hu2 := Finset.card_union_le ({v0, v1} : Finset V) ((G.neighborFinset v0 \ {v1}) ∪ (G.neighborFinset v1 \ {v0}))
        have hc0 : (G.neighborFinset v0 \ {v1}).card = 2 := by
          rw [Finset.card_sdiff_of_subset hv1m, ← SimpleGraph.degree, hboth3.1]; simp
        have hc1 : (G.neighborFinset v1 \ {v0}).card = 2 := by
          rw [Finset.card_sdiff_of_subset hv0m, ← SimpleGraph.degree, hboth3.2]; simp
        have hc01 : ({v0, v1} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      · have hu1 := Finset.card_union_le ({v0, v1} : Finset V) (G.neighborFinset v0 \ {v1})
        have hu2 := Finset.card_union_le (({v0, v1} : Finset V) ∪ (G.neighborFinset v0 \ {v1})) (G.neighborFinset v1 \ {v0})
        have hc0 : (G.neighborFinset v0 \ {v1}).card = G.degree v0 - 1 := by
          rw [Finset.card_sdiff_of_subset hv1m, ← SimpleGraph.degree]; simp
        have hc1 : (G.neighborFinset v1 \ {v0}).card = G.degree v1 - 1 := by
          rw [Finset.card_sdiff_of_subset hv0m, ← SimpleGraph.degree]; simp
        have hc01 : ({v0, v1} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
  have hleaf_end : ∀ y v x, G.degree y = 2 → G.Adj y v → G.Adj y x → G.Adj v x →
      ∀ (hv3 : G.degree v = 3), G.degree x = 2 →
      (e.symm ⟨v, not_apex_of_deg_three G hv3⟩).val = 0 ∨
      (e.symm ⟨v, not_apex_of_deg_three G hv3⟩).val = m - 1 := by
    intro y v x hdy hyv hyx hvx hv3 hx2
    have hvsp := not_apex_of_deg_three G hv3
    have hdeg1 := spine_deg_le_one_of_leaf G hdeg3 hnobarb hdy hyv hyx hvx hv3 hx2 hvsp
    let i := e.symm ⟨v, hvsp⟩
    by_contra hnot
    push Not at hnot
    have hi0 : 0 < i.val := by omega
    have him : i.val + 1 < m := by omega
    let j1 : Fin m := ⟨i.val - 1, by omega⟩
    let j2 : Fin m := ⟨i.val + 1, him⟩
    have hj12 : e j1 ≠ e j2 := fun h => by have := congrArg Fin.val (e.injective h); dsimp [j1, j2] at this; omega
    have ha1 : H.Adj ⟨v, hvsp⟩ (e j1) := by
      have : e i = ⟨v, hvsp⟩ := e.apply_symm_apply _
      rw [← this]; exact (hpath i j1).mpr (Or.inr (by dsimp [j1]; omega))
    have ha2 : H.Adj ⟨v, hvsp⟩ (e j2) := by
      have : e i = ⟨v, hvsp⟩ := e.apply_symm_apply _
      rw [← this]; exact (hpath i j2).mpr (Or.inl rfl)
    have hsub : ({e j1, e j2} : Finset {x : V // ¬ isApex G x}) ⊆ H.neighborFinset ⟨v, hvsp⟩ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hj12, ← SimpleGraph.degree] at hc
    dsimp only [H] at hc
    omega
  let ord := Fintype.equivFin V
  let leafColor : V → Fin 5 := fun w =>
    if h : isLeafApex G w then
      let v := h.2.choose
      let x := h.2.choose_spec.choose
      let hv3 : G.degree v = 3 := h.2.choose_spec.choose_spec.2.2.2.1
      let i := e.symm ⟨v, not_apex_of_deg_three G hv3⟩
      if (ord w).val < (ord x).val then
        if i.val = 0 then (2 : Fin 5)
        else ⟨3 - (m - 1) % 3 - (m - 2) % 3, by omega⟩
      else (3 : Fin 5)
    else (3 : Fin 5)
  let c : V → Fin 5 := fun w =>
    if h : ¬ isApex G w then ⟨(e.symm ⟨w, h⟩).val % 3, by omega⟩
    else if isInlineApex G w then (3 : Fin 5)
    else leafColor w
  have hc_ne4 : ∀ w, c w ≠ 4 := by
    intro w
    dsimp only [c]
    by_cases h1 : ¬ isApex G w
    · rw [dite_eq_left h1]; intro h4; have := congrArg Fin.val h4; dsimp at this; omega
    · rw [dite_eq_right h1]
      by_cases h2 : isInlineApex G w
      · rw [ite_eq_left h2]; decide
      · rw [ite_eq_right h2]; dsimp only [leafColor]
        by_cases h3 : isLeafApex G w
        · rw [dite_eq_left h3]
          by_cases h4 : (ord w).val < (ord h3.2.choose_spec.choose).val
          · rw [ite_eq_left h4]
            by_cases h5 : (e.symm ⟨h3.2.choose, not_apex_of_deg_three G h3.2.choose_spec.choose_spec.2.2.2.1⟩).val = 0
            · rw [ite_eq_left h5]; decide
            · rw [ite_eq_right h5]; intro h4e; have := congrArg Fin.val h4e; dsimp at this; omega
          · rw [ite_eq_right h4]; decide
        · rw [dite_eq_right h3]; decide
  have hleaf_spec : ∀ w (hw : isLeafApex G w),
      ∃ (v x : V) (hv3 : G.degree v = 3), G.Adj w v ∧ G.Adj w x ∧ G.Adj v x ∧ G.degree x = 2 ∧
        G.neighborFinset w = {v, x} ∧ G.neighborFinset x = {v, w} ∧ isLeafApex G x ∧
        ((e.symm ⟨v, not_apex_of_deg_three G hv3⟩).val = 0 ∨
         (e.symm ⟨v, not_apex_of_deg_three G hv3⟩).val = m - 1) ∧
        c w = (if (ord w).val < (ord x).val then
          (if (e.symm ⟨v, not_apex_of_deg_three G hv3⟩).val = 0 then (2 : Fin 5)
           else ⟨3 - (m - 1) % 3 - (m - 2) % 3, by omega⟩)
          else (3 : Fin 5)) := by
    intro w hw
    let v := hw.2.choose
    let x := hw.2.choose_spec.choose
    have hspec := hw.2.choose_spec.choose_spec
    have ⟨hnw, hnx, hxleaf, _⟩ := leaf_partner_info G hdeg3 hnobarb hw.1 hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2
    have hend := hleaf_end w v x hw.1 hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2
    have hcw : c w = (if (ord w).val < (ord x).val then
        (if (e.symm ⟨v, not_apex_of_deg_three G hspec.2.2.2.1⟩).val = 0 then (2 : Fin 5)
         else ⟨3 - (m - 1) % 3 - (m - 2) % 3, by omega⟩)
        else (3 : Fin 5)) := by
      have hnap : ¬ ¬ isApex G w := fun h => h (Or.inr hw)
      have hnin : ¬ isInlineApex G w := fun h => not_inline_and_leaf G ⟨h, hw⟩
      dsimp only [c, leafColor]
      rw [dite_eq_right hnap, ite_eq_right hnin, dite_eq_left hw]
    exact ⟨v, x, hspec.2.2.2.1, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2, hnw, hnx, hxleaf, hend, hcw⟩
  refine ⟨c, fun p q hpq hceq => ?_⟩
  rw [ite_eq_right (hc_ne4 p)]
  by_cases hp : ¬ isApex G p
  · by_cases hq : ¬ isApex G q
    · let ip := e.symm ⟨p, hp⟩
      let iq := e.symm ⟨q, hq⟩
      have hcp : c p = ⟨ip.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hp]
      have hcq : c q = ⟨iq.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hq]
      rw [hcp, hcq] at hceq
      have hmod : ip.val % 3 = iq.val % 3 := congrArg Fin.val hceq
      have hne_ij : ip ≠ iq := fun h => hpq (by
        have := congrArg (fun k => (e k).1) h
        simpa [ip, iq] using this)
      have hdist3 : ip.val + 3 ≤ iq.val ∨ iq.val + 3 ≤ ip.val := by
        have : ip.val ≠ iq.val := fun h => hne_ij (Fin.ext h)
        omega
      have hpe : (e ip).1 = p := by simp [ip]
      have hqe : (e iq).1 = q := by simp [iq]
      rw [← hpe, ← hqe]
      refine no_short_path_spine_spine G (fun h => hne_ij (e.injective h)) ?_ ?_
      · rw [hpath]; omega
      · rintro w ⟨h1, h2⟩
        let iw := e.symm w
        have hwe : e iw = w := e.apply_symm_apply w
        rw [← hwe] at h1 h2; rw [hpath] at h1 h2
        omega
    · push Not at hq
      rcases hq with hqin | hqleaf
      · exfalso
        have hcp : (c p).val < 3 := by dsimp only [c]; rw [dite_eq_left hp]; dsimp; omega
        have hcq : c q = 3 := by
          dsimp only [c]; rw [dite_eq_right (fun h => h (Or.inl hqin)), ite_eq_left hqin]
        rw [hcq] at hceq; have := congrArg Fin.val hceq; dsimp at this; omega
      · obtain ⟨v, x, hv3, hqv, hqx, hvx, hx2, hnq, hnx, _, hend, hcq⟩ := hleaf_spec q hqleaf
        let ip := e.symm ⟨p, hp⟩
        have hcp : c p = ⟨ip.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hp]
        have hlt_ord : (ord q).val < (ord x).val := by
          by_contra hge
          rw [ite_eq_right hge] at hcq
          rw [hcp, hcq] at hceq
          have := congrArg Fin.val hceq; dsimp at this; omega
        rw [ite_eq_left hlt_ord] at hcq
        have hvsp := not_apex_of_deg_three G hv3
        let iv := e.symm ⟨v, hvsp⟩
        have hpe : (e ip).1 = p := by simp [ip]
        have hve : (e iv).1 = v := by simp [iv]
        have hnot_close : ip ≠ iv ∧ ¬ H.Adj (e iv) (e ip) := by
          rcases hend with h0 | hm1
          · rw [ite_eq_left h0] at hcq
            rw [hcp, hcq] at hceq
            have hmod : ip.val % 3 = 2 := congrArg Fin.val hceq
            constructor
            · intro h; rw [h] at hmod; omega
            · rw [hpath]; omega
          · have hne0 : iv.val ≠ 0 := by omega
            rw [ite_eq_right hne0] at hcq
            rw [hcp, hcq] at hceq
            have hmod : ip.val % 3 = 3 - (m - 1) % 3 - (m - 2) % 3 := congrArg Fin.val hceq
            constructor
            · intro h; rw [h] at hmod; omega
            · rw [hpath]; omega
        rw [SimpleGraph.edist_comm]
        refine two_lt_edist_of_no_short_path G hpq.symm ?_ ?_
        · intro hadj
          have hm : p ∈ ({v, x} : Finset V) := by rw [← hnq, mem_neighborFinset]; exact hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hnot_close.1 (e.injective (Subtype.ext (hpe.trans hve.symm)))
          · exact hp (Or.inr ⟨hx2, v, q, hvx.symm, hqx.symm, hqv.symm, hv3, hqleaf.1⟩)
        · rintro w ⟨hqw, hwp⟩
          have hm : w ∈ ({v, x} : Finset V) := by rw [← hnq, mem_neighborFinset]; exact hqw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hnot_close.2 (show G.Adj (e iv).1 (e ip).1 by rw [hve, hpe]; exact hwp)
          · have hpm : p ∈ ({v, q} : Finset V) := by rw [← hnx, mem_neighborFinset]; exact hwp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
            rcases hpm with rfl | rfl
            · exact hnot_close.1 (e.injective (Subtype.ext (hpe.trans hve.symm)))
            · exact hp (Or.inr hqleaf)
  · push Not at hp
    by_cases hq : ¬ isApex G q
    · rcases hp with hpin | hpleaf
      · exfalso
        have hcq : (c q).val < 3 := by dsimp only [c]; rw [dite_eq_left hq]; dsimp; omega
        have hcp : c p = 3 := by
          dsimp only [c]; rw [dite_eq_right (fun h => h (Or.inl hpin)), ite_eq_left hpin]
        rw [hcp] at hceq; have := congrArg Fin.val hceq; dsimp at this; omega
      · obtain ⟨v, x, hv3, hpv, hpx, hvx, hx2, hnp, hnx, _, hend, hcp⟩ := hleaf_spec p hpleaf
        let iq := e.symm ⟨q, hq⟩
        have hcq : c q = ⟨iq.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hq]
        have hlt_ord : (ord p).val < (ord x).val := by
          by_contra hge
          rw [ite_eq_right hge] at hcp
          rw [hcp, hcq] at hceq
          have := congrArg Fin.val hceq; dsimp at this; omega
        rw [ite_eq_left hlt_ord] at hcp
        have hvsp := not_apex_of_deg_three G hv3
        let iv := e.symm ⟨v, hvsp⟩
        have hqe : (e iq).1 = q := by simp [iq]
        have hve : (e iv).1 = v := by simp [iv]
        have hnot_close : iq ≠ iv ∧ ¬ H.Adj (e iv) (e iq) := by
          rcases hend with h0 | hm1
          · rw [ite_eq_left h0] at hcp
            rw [hcp, hcq] at hceq
            have hmod : 2 = iq.val % 3 := congrArg Fin.val hceq
            constructor
            · intro h; rw [h] at hmod; omega
            · rw [hpath]; omega
          · have hne0 : iv.val ≠ 0 := by omega
            rw [ite_eq_right hne0] at hcp
            rw [hcp, hcq] at hceq
            have hmod : 3 - (m - 1) % 3 - (m - 2) % 3 = iq.val % 3 := congrArg Fin.val hceq
            constructor
            · intro h; rw [h] at hmod; omega
            · rw [hpath]; omega
        refine two_lt_edist_of_no_short_path G hpq ?_ ?_
        · intro hadj
          have hm : q ∈ ({v, x} : Finset V) := by rw [← hnp, mem_neighborFinset]; exact hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hnot_close.1 (e.injective (Subtype.ext (hqe.trans hve.symm)))
          · exact hq (Or.inr ⟨hx2, v, p, hvx.symm, hpx.symm, hpv.symm, hv3, hpleaf.1⟩)
        · rintro w ⟨hpw, hwq⟩
          have hm : w ∈ ({v, x} : Finset V) := by rw [← hnp, mem_neighborFinset]; exact hpw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hnot_close.2 (show G.Adj (e iv).1 (e iq).1 by rw [hve, hqe]; exact hwq)
          · have hqm : q ∈ ({v, p} : Finset V) := by rw [← hnx, mem_neighborFinset]; exact hwq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
            rcases hqm with rfl | rfl
            · exact hnot_close.1 (e.injective (Subtype.ext (hqe.trans hve.symm)))
            · exact hq (Or.inr hpleaf)
    · push Not at hq
      have hleaf_inline_dist : ∀ a b, isLeafApex G a → isInlineApex G b → (2 : ℕ∞) < G.edist a b := by
        intro a b haleaf hbin
        obtain ⟨v, x, hv3, hav, hax, hvx, hx2, hna, hnx, hxleaf, _, _⟩ := hleaf_spec a haleaf
        have ⟨_, _, _, hz_info⟩ := leaf_partner_info G hdeg3 hnobarb haleaf.1 hav hax hvx hv3 hx2
        have hab : a ≠ b := fun h => not_inline_and_leaf G ⟨h ▸ hbin, haleaf⟩
        refine two_lt_edist_of_no_short_path G hab ?_ ?_
        · intro hadj
          have hm : b ∈ ({v, x} : Finset V) := by rw [← hna, mem_neighborFinset]; exact hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact not_apex_of_deg_three G hv3 (Or.inl hbin)
          · exact not_inline_and_leaf G ⟨hbin, hxleaf⟩
        · rintro w ⟨haw, hwb⟩
          have hm : w ∈ ({v, x} : Finset V) := by rw [← hna, mem_neighborFinset]; exact haw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · have hbx : b ≠ x := fun h => not_inline_and_leaf G ⟨h ▸ hbin, hxleaf⟩
            exact (hz_info b hwb hbx hab.symm).2 (Or.inl hbin)
          · have hbm : b ∈ ({v, a} : Finset V) := by rw [← hnx, mem_neighborFinset]; exact hwb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
            rcases hbm with rfl | rfl
            · exact not_apex_of_deg_three G hv3 (Or.inl hbin)
            · exact hab rfl
      rcases hp with hpin | hpleaf <;> rcases hq with hqin | hqleaf
      · exact no_short_path_inline_inline G hsat1 hnodiam hpq hpin hqin
      · rw [SimpleGraph.edist_comm]; exact hleaf_inline_dist q p hqleaf hpin
      · exact hleaf_inline_dist p q hpleaf hqin
      · obtain ⟨v1, x1, hv1_3, hpv1, hpx1, hvx1, hx1_2, hnp, hnx1, hx1leaf, hend1, hcp⟩ := hleaf_spec p hpleaf
        obtain ⟨v2, x2, hv2_3, hqv2, hqx2, hvx2, hx2_2, hnq, hnx2, hx2leaf, hend2, hcq⟩ := hleaf_spec q hqleaf
        by_cases hv12 : v1 = v2
        · subst hv12
          have hq_eq_x1 : q = x1 := by
            have ⟨_, _, _, hz_info⟩ := leaf_partner_info G hdeg3 hnobarb hpleaf.1 hpv1 hpx1 hvx1 hv1_3 hx1_2
            by_contra hqx1
            exact (hz_info q hqv2.symm hqx1 hpq.symm).2 (Or.inr hqleaf)
          have hp_eq_x2 : p = x2 := by
            have ⟨_, _, _, hz_info⟩ := leaf_partner_info G hdeg3 hnobarb hqleaf.1 hqv2 hqx2 hvx2 hv1_3 hx2_2
            by_contra hpx2
            exact (hz_info p hpv1.symm hpx2 hpq).2 (Or.inr hpleaf)
          subst hq_eq_x1; subst hp_eq_x2
          exfalso
          have hord_ne : (ord p).val ≠ (ord q).val := fun h => hpq (ord.injective (Fin.ext h))
          by_cases hlt : (ord p).val < (ord q).val
          · have hgt : ¬ (ord q).val < (ord p).val := by omega
            rw [ite_eq_left hlt] at hcp; rw [ite_eq_right hgt] at hcq
            rw [hcp, hcq] at hceq
            split_ifs at hceq
            · exact absurd hceq (by decide)
            · have := congrArg Fin.val hceq; dsimp at this; omega
          · have hgt : (ord q).val < (ord p).val := by omega
            rw [ite_eq_right hlt] at hcp; rw [ite_eq_left hgt] at hcq
            rw [hcp, hcq] at hceq
            split_ifs at hceq
            · exact absurd hceq (by decide)
            · have := congrArg Fin.val hceq; dsimp at this; omega
        · have hv1sp := not_apex_of_deg_three G hv1_3
          have hv2sp := not_apex_of_deg_three G hv2_3
          have hnv12 : ¬ G.Adj v1 v2 := by
            intro hadj
            have h1 := e.apply_symm_apply ⟨v1, hv1sp⟩
            have h2 := e.apply_symm_apply ⟨v2, hv2sp⟩
            have hadjH : H.Adj (e (e.symm ⟨v1, hv1sp⟩)) (e (e.symm ⟨v2, hv2sp⟩)) := by
              change G.Adj _ _; rw [h1, h2]; exact hadj
            rw [hpath] at hadjH
            rcases hend1 with h1e | h1e <;> rcases hend2 with h2e | h2e <;> omega
          have hqx1 : q ≠ x1 := by
            rintro rfl
            have hm : v2 ∈ ({v1, p} : Finset V) := by rw [← hnx1, mem_neighborFinset]; exact hqv2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact hv12 rfl
            · exact not_apex_of_deg_three G hv2_3 (Or.inr hpleaf)
          refine two_lt_edist_of_no_short_path G hpq ?_ ?_
          · intro hadj
            have hm : q ∈ ({v1, x1} : Finset V) := by rw [← hnp, mem_neighborFinset]; exact hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact not_apex_of_deg_three G hv1_3 (Or.inr hqleaf)
            · exact hqx1 rfl
          · rintro w ⟨hpw, hwq⟩
            have hm1 : w ∈ ({v1, x1} : Finset V) := by rw [← hnp, mem_neighborFinset]; exact hpw
            have hm2 : w ∈ ({v2, x2} : Finset V) := by rw [← hnq, mem_neighborFinset]; exact hwq.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            rcases hm1 with rfl | rfl <;> rcases hm2 with h | h
            · exact hv12 h
            · rw [h] at hv1_3; omega
            · rw [← h] at hv2_3; omega
            · have hm : v2 ∈ ({v1, p} : Finset V) := by
                rw [← hnx1, mem_neighborFinset, h]; exact hvx2.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hv12 rfl
              · exact not_apex_of_deg_three G hv2_3 (Or.inr hpleaf)

private lemma color_connected_of_spine_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    (hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → ∃ w, G.Adj u w ∧ G.Adj v w)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    {m : ℕ} (hm3 : 3 ≤ m) (e : Fin m ≃ {x : V // ¬ isApex G x})
    (hcyc : ∀ i j : Fin m,
      (G.induce {x : V | ¬ isApex G x}).Adj (e i) (e j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) :
    ∃ c : V → Fin 5, ∀ p q, p ≠ q → c p = c q →
      (if c p = 4 then (4 : ℕ∞) else (2 : ℕ∞)) < G.edist p q := by
  classical
  let H := G.induce {x : V | ¬ isApex G x}
  have hno_leaf : ∀ y, ¬ isLeafApex G y := by
    rintro y ⟨hdy, v, x, hyv, hyx, hvx, hv3, hx2⟩
    have hvsp := not_apex_of_deg_three G hv3
    have hdeg1 := spine_deg_le_one_of_leaf G hdeg3 hnobarb hdy hyv hyx hvx hv3 hx2 hvsp
    let i := e.symm ⟨v, hvsp⟩
    let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hj12 : e j1 ≠ e j2 := by
      intro h
      have hv := congrArg Fin.val (e.injective h)
      dsimp [j1, j2] at hv
      have h1 : (i.val + 1) % m = if i.val + 1 < m then i.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : i.val + 1 = m := by omega
          simp [this]
      have h2 : (i.val + m - 1) % m = if i.val = 0 then m - 1 else i.val - 1 := by
        split_ifs with h0
        · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        · have : i.val + m - 1 = (i.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hv
      split_ifs at hv <;> omega
    have ha1 : H.Adj ⟨v, hvsp⟩ (e j1) := by
      have : e i = ⟨v, hvsp⟩ := e.apply_symm_apply _
      rw [← this]; exact (hcyc i j1).mpr (Or.inl rfl)
    have ha2 : H.Adj ⟨v, hvsp⟩ (e j2) := by
      have : e i = ⟨v, hvsp⟩ := e.apply_symm_apply _
      rw [← this]; refine (hcyc i j2).mpr (Or.inr ?_)
      dsimp [j2]
      by_cases hi0 : i.val = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_self]
      · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)]
        have h2 : i.val - 1 + 1 = i.val := by omega
        rw [h2, Nat.mod_eq_of_lt i.2]
    have hsub : ({e j1, e j2} : Finset {x : V // ¬ isApex G x}) ⊆ H.neighborFinset ⟨v, hvsp⟩ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hj12, ← SimpleGraph.degree] at hc
    dsimp only [H] at hc
    omega
  have hmod_cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod_cases with hm0 | hm1 | hm2
  · let c : V → Fin 5 := fun w =>
      if h : ¬ isApex G w then ⟨(e.symm ⟨w, h⟩).val % 3, by omega⟩ else (3 : Fin 5)
    refine ⟨c, fun p q hpq hceq => ?_⟩
    have hne4 : c p ≠ 4 := by
      dsimp only [c]
      by_cases h : ¬ isApex G p
      · rw [dite_eq_left h]; intro h4; have := congrArg Fin.val h4; dsimp at this; omega
      · rw [dite_eq_right h]; decide
    rw [ite_eq_right hne4]
    by_cases hp : ¬ isApex G p
    · by_cases hq : ¬ isApex G q
      · let ip := e.symm ⟨p, hp⟩
        let iq := e.symm ⟨q, hq⟩
        have hcp : c p = ⟨ip.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hp]
        have hcq : c q = ⟨iq.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hq]
        rw [hcp, hcq] at hceq
        have hmod : ip.val % 3 = iq.val % 3 := congrArg Fin.val hceq
        have hne_ij : ip ≠ iq := fun h => hpq (by have := congrArg (fun k => (e k).1) h; simpa [ip, iq] using this)
        have hval_ne : ip.val ≠ iq.val := fun h => hne_ij (Fin.ext h)
        have hpe : (e ip).1 = p := by simp [ip]
        have hqe : (e iq).1 = q := by simp [iq]
        rw [← hpe, ← hqe]
        refine no_short_path_spine_spine G (fun h => hne_ij (e.injective h)) ?_ ?_
        · rw [hcyc, mod_succ_eq_iff ip.2 iq.2, mod_succ_eq_iff iq.2 ip.2]; omega
        · rintro w ⟨h1, h2⟩
          let iw := e.symm w
          have hwe : e iw = w := e.apply_symm_apply w
          rw [← hwe] at h1 h2
          rw [hcyc, mod_succ_eq_iff ip.2 iw.2, mod_succ_eq_iff iw.2 ip.2] at h1
          rw [hcyc, mod_succ_eq_iff iw.2 iq.2, mod_succ_eq_iff iq.2 iw.2] at h2
          omega
      · exfalso
        have hcp : (c p).val < 3 := by dsimp only [c]; rw [dite_eq_left hp]; dsimp; omega
        have hcq : c q = 3 := by dsimp only [c]; rw [dite_eq_right hq]
        rw [hcq] at hceq; have := congrArg Fin.val hceq; dsimp at this; omega
    · by_cases hq : ¬ isApex G q
      · exfalso
        have hcq : (c q).val < 3 := by dsimp only [c]; rw [dite_eq_left hq]; dsimp; omega
        have hcp : c p = 3 := by dsimp only [c]; rw [dite_eq_right hp]
        rw [hcp] at hceq; have := congrArg Fin.val hceq; dsimp at this; omega
      · push Not at hp hq
        have hpin : isInlineApex G p := hp.resolve_right (hno_leaf p)
        have hqin : isInlineApex G q := hq.resolve_right (hno_leaf q)
        exact no_short_path_inline_inline G hsat1 hnodiam hpq hpin hqin
  · let c : V → Fin 5 := fun w =>
      if h : ¬ isApex G w then
        let i := (e.symm ⟨w, h⟩).val
        if i = m - 1 then (4 : Fin 5) else ⟨i % 3, by omega⟩
      else (3 : Fin 5)
    refine ⟨c, fun p q hpq hceq => ?_⟩
    by_cases hp4 : c p = 4
    · exfalso
      have hq4 : c q = 4 := hceq.symm.trans hp4
      have h_eq_last : ∀ w, c w = 4 → w = (e ⟨m - 1, by omega⟩).1 := by
        intro w hw
        dsimp only [c] at hw
        by_cases h1 : ¬ isApex G w
        · rw [dite_eq_left h1] at hw
          by_cases h2 : (e.symm ⟨w, h1⟩).val = m - 1
          · have : e.symm ⟨w, h1⟩ = ⟨m - 1, by omega⟩ := Fin.ext h2
            have := congrArg (fun k => (e k).1) this
            simpa using this
          · rw [ite_eq_right h2] at hw
            have := congrArg Fin.val hw; dsimp at this; omega
        · rw [dite_eq_right h1] at hw; exact absurd hw (by decide)
      exact hpq ((h_eq_last p hp4).trans (h_eq_last q hq4).symm)
    · rw [ite_eq_right hp4]
      by_cases hp : ¬ isApex G p
      · by_cases hq : ¬ isApex G q
        · let ip := e.symm ⟨p, hp⟩
          let iq := e.symm ⟨q, hq⟩
          have hip_lt : ip.val ≠ m - 1 := by
            intro h; apply hp4; dsimp only [c]; rw [dite_eq_left hp, ite_eq_left h]
          have hiq_lt : iq.val ≠ m - 1 := by
            intro h; apply hp4; rw [hceq]; dsimp only [c]; rw [dite_eq_left hq, ite_eq_left h]
          have hcp : c p = ⟨ip.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hp, ite_eq_right hip_lt]
          have hcq : c q = ⟨iq.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hq, ite_eq_right hiq_lt]
          rw [hcp, hcq] at hceq
          have hmod : ip.val % 3 = iq.val % 3 := congrArg Fin.val hceq
          have hne_ij : ip ≠ iq := fun h => hpq (by have := congrArg (fun k => (e k).1) h; simpa [ip, iq] using this)
          have hval_ne : ip.val ≠ iq.val := fun h => hne_ij (Fin.ext h)
          have hpe : (e ip).1 = p := by simp [ip]
          have hqe : (e iq).1 = q := by simp [iq]
          rw [← hpe, ← hqe]
          refine no_short_path_spine_spine G (fun h => hne_ij (e.injective h)) ?_ ?_
          · rw [hcyc, mod_succ_eq_iff ip.2 iq.2, mod_succ_eq_iff iq.2 ip.2]; omega
          · rintro w ⟨h1, h2⟩
            let iw := e.symm w
            have hwe : e iw = w := e.apply_symm_apply w
            rw [← hwe] at h1 h2
            rw [hcyc, mod_succ_eq_iff ip.2 iw.2, mod_succ_eq_iff iw.2 ip.2] at h1
            rw [hcyc, mod_succ_eq_iff iw.2 iq.2, mod_succ_eq_iff iq.2 iw.2] at h2
            omega
        · exfalso
          have hcp : (c p).val < 3 := by
            dsimp only [c] at hp4 ⊢
            rw [dite_eq_left hp] at hp4 ⊢
            split_ifs at hp4 ⊢ with h
            · exact absurd rfl hp4
            · dsimp; omega
          have hcq : c q = 3 := by dsimp only [c]; rw [dite_eq_right hq]
          rw [hcq] at hceq; have := congrArg Fin.val hceq; dsimp at this; omega
      · by_cases hq : ¬ isApex G q
        · exfalso
          have hq4 : c q ≠ 4 := fun h => hp4 (hceq.trans h)
          have hcq : (c q).val < 3 := by
            dsimp only [c] at hq4 ⊢
            rw [dite_eq_left hq] at hq4 ⊢
            split_ifs at hq4 ⊢ with h
            · exact absurd rfl hq4
            · dsimp; omega
          have hcp : c p = 3 := by dsimp only [c]; rw [dite_eq_right hp]
          rw [hcp] at hceq; have := congrArg Fin.val hceq; dsimp at this; omega
        · push Not at hp hq
          have hpin : isInlineApex G p := hp.resolve_right (hno_leaf p)
          have hqin : isInlineApex G q := hq.resolve_right (hno_leaf q)
          exact no_short_path_inline_inline G hsat1 hnodiam hpq hpin hqin
  · have hm5 : 5 ≤ m := by omega
    have hrot_ex : ∃ e' : Fin m ≃ {x : V // ¬ isApex G x},
        (∀ i j : Fin m, H.Adj (e' i) (e' j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
        ((∃ y0, isInlineApex G y0) →
          ∃ y0, isInlineApex G y0 ∧
            G.Adj y0 (e' ⟨m - 3, by omega⟩).1 ∧ G.Adj y0 (e' ⟨m - 2, by omega⟩).1) := by
      by_cases hex : ∃ y0, isInlineApex G y0
      · obtain ⟨y0, hy0⟩ := hex
        rcases hy0 with ⟨hdy0, u, v, huv, hyu, hyv, huv_adj, hu3, hv3⟩
        let iu := e.symm ⟨u, not_apex_of_deg_three G hu3⟩
        let iv := e.symm ⟨v, not_apex_of_deg_three G hv3⟩
        have hadj_uv : H.Adj (e iu) (e iv) := by
          change G.Adj _ _; simp only [iu, iv, Equiv.apply_symm_apply]; exact huv_adj
        rw [hcyc] at hadj_uv
        have hs_ex : ∃ (s : ℕ) (hsm : s < m),
            G.Adj y0 (e ⟨s, hsm⟩).1 ∧ G.Adj y0 (e ⟨(s + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
          rcases hadj_uv with h | h
          · refine ⟨iu.val, iu.2, ?_, ?_⟩
            · have : e ⟨iu.val, iu.2⟩ = ⟨u, not_apex_of_deg_three G hu3⟩ := e.apply_symm_apply _
              rw [this]; exact hyu
            · have : (⟨(iu.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iv := Fin.ext h
              rw [this]; simp [iv, hyv]
          · refine ⟨iv.val, iv.2, ?_, ?_⟩
            · have : e ⟨iv.val, iv.2⟩ = ⟨v, not_apex_of_deg_three G hv3⟩ := e.apply_symm_apply _
              rw [this]; exact hyv
            · have : (⟨(iv.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = iu := Fin.ext h
              rw [this]; simp [iu, hyu]
        obtain ⟨s, hsm, hys1, hys2⟩ := hs_ex
        let shift := (s + 3) % m
        let rot : Fin m ≃ Fin m :=
          { toFun := fun j => ⟨(j.val + shift) % m, Nat.mod_lt _ (by omega)⟩
            invFun := fun k => ⟨(k.val + m - shift) % m, Nat.mod_lt _ (by omega)⟩
            left_inv := fun j => by
              ext; dsimp
              have hsh : shift < m := Nat.mod_lt _ (by omega)
              have hj : j.val < m := j.2
              have : ((j.val + shift) % m + m - shift) % m = j.val := by
                by_cases hlt : j.val + shift < m
                · rw [Nat.mod_eq_of_lt hlt]
                  have : j.val + shift + m - shift = j.val + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
                · have hsub : (j.val + shift) % m = j.val + shift - m := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hsub]
                  have : j.val + shift - m + m - shift = j.val := by omega
                  rw [this, Nat.mod_eq_of_lt hj]
              exact this
            right_inv := fun k => by
              ext; dsimp
              have hsh : shift < m := Nat.mod_lt _ (by omega)
              have hk : k.val < m := k.2
              have : ((k.val + m - shift) % m + shift) % m = k.val := by
                by_cases hlt : shift ≤ k.val
                · have hsub : (k.val + m - shift) % m = k.val - shift := by
                    have : k.val + m - shift = (k.val - shift) + m := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hsub]
                  have : k.val - shift + shift = k.val := by omega
                  rw [this, Nat.mod_eq_of_lt hk]
                · rw [Nat.mod_eq_of_lt (by omega : k.val + m - shift < m)]
                  have : k.val + m - shift + shift = k.val + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
              exact this }
        let e' : Fin m ≃ {x : V // ¬ isApex G x} := rot.trans e
        refine ⟨e', fun i j => ?_, fun _ => ?_⟩
        · change H.Adj (e (rot i)) (e (rot j)) ↔ _
          rw [hcyc]
          have hsh : shift < m := Nat.mod_lt _ (by omega)
          have hstep : ∀ a b : Fin m, ((a.val + shift) % m + 1) % m = (b.val + shift) % m ↔
              (a.val + 1) % m = b.val := by
            intro a b
            have ha := a.2; have hb := b.2
            have h1 : ((a.val + shift) % m + 1) % m = ((a.val + 1) % m + shift) % m := by
              rw [Nat.mod_add_mod, Nat.mod_add_mod]
              congr 1; omega
            rw [h1]
            constructor
            · intro h
              have := congrArg (fun x => (x + m - shift) % m) h
              have hleft : (((a.val + 1) % m + shift) % m + m - shift) % m = (a.val + 1) % m := by
                have := congrArg Fin.val (rot.left_inv ⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
                exact this
              have hright : ((b.val + shift) % m + m - shift) % m = b.val :=
                congrArg Fin.val (rot.left_inv b)
              rw [hleft, hright] at this
              exact this
            · intro h; rw [h]
          exact or_congr (hstep i j) (hstep j i)
        · refine ⟨y0, ⟨hdy0, u, v, huv, hyu, hyv, huv_adj, hu3, hv3⟩, ?_, ?_⟩
          · have hidx1 : rot ⟨m - 3, by omega⟩ = ⟨s, hsm⟩ := by
              ext; dsimp [rot, shift]
              rw [Nat.add_mod_mod]
              have : m - 3 + (s + 3) = s + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hsm]
            change G.Adj y0 (e (rot ⟨m - 3, by omega⟩)).1
            rw [hidx1]; exact hys1
          · have hidx2 : rot ⟨m - 2, by omega⟩ = ⟨(s + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp [rot, shift]
              rw [Nat.add_mod_mod]
              have : m - 2 + (s + 3) = (s + 1) + m := by omega
              rw [this, Nat.add_mod_right]
            change G.Adj y0 (e (rot ⟨m - 2, by omega⟩)).1
            rw [hidx2]; exact hys2
      · exact ⟨e, hcyc, fun h => absurd h hex⟩
    obtain ⟨e', hcyc', hrot_in⟩ := hrot_ex
    let v_m2 := (e' ⟨m - 2, by omega⟩).1
    let c : V → Fin 5 := fun w =>
      if h : ¬ isApex G w then
        let i := (e'.symm ⟨w, h⟩).val
        if i = m - 1 then (4 : Fin 5)
        else if i = m - 2 then (3 : Fin 5)
        else ⟨i % 3, by omega⟩
      else if G.Adj w v_m2 then (0 : Fin 5)
      else (3 : Fin 5)
    refine ⟨c, fun p q hpq hceq => ?_⟩
    by_cases hp4 : c p = 4
    · exfalso
      have hq4 : c q = 4 := hceq.symm.trans hp4
      have h_eq_last : ∀ w, c w = 4 → w = (e' ⟨m - 1, by omega⟩).1 := by
        intro w hw
        dsimp only [c] at hw
        by_cases h1 : ¬ isApex G w
        · rw [dite_eq_left h1] at hw
          by_cases h2 : (e'.symm ⟨w, h1⟩).val = m - 1
          · have : e'.symm ⟨w, h1⟩ = ⟨m - 1, by omega⟩ := Fin.ext h2
            have := congrArg (fun k => (e' k).1) this
            simpa using this
          · rw [ite_eq_right h2] at hw
            by_cases h3 : (e'.symm ⟨w, h1⟩).val = m - 2
            · rw [ite_eq_left h3] at hw; exact absurd hw (by decide)
            · rw [ite_eq_right h3] at hw; have := congrArg Fin.val hw; dsimp at this; omega
        · rw [dite_eq_right h1] at hw
          by_cases h4 : G.Adj w v_m2
          · rw [ite_eq_left h4] at hw; exact absurd hw (by decide)
          · rw [ite_eq_right h4] at hw; exact absurd hw (by decide)
      exact hpq ((h_eq_last p hp4).trans (h_eq_last q hq4).symm)
    · rw [ite_eq_right hp4]
      have hq4 : c q ≠ 4 := fun h => hp4 (hceq.trans h)
      have hin_sp_dist : ∀ a b, isInlineApex G a → ¬ isApex G b → c a = c b → (2 : ℕ∞) < G.edist a b := by
        intro a b hain hbsp hcab
        obtain ⟨y0, hy0in, hy0_m3, hy0_m2⟩ := hrot_in ⟨a, hain⟩
        let ib := e'.symm ⟨b, hbsp⟩
        have hbe : (e' ib).1 = b := by simp [ib]
        have hcb4 : c b ≠ 4 := by
          intro h4
          have : c a = 4 := hcab.trans h4
          dsimp only [c] at this
          rw [dite_eq_right (fun h => h (Or.inl hain))] at this
          split_ifs at this <;> exact absurd this (by decide)
        have hib_ne_m1 : ib.val ≠ m - 1 := by
          intro h; apply hcb4; dsimp only [c]; rw [dite_eq_left hbsp, ite_eq_left h]
        by_cases ha_m2 : G.Adj a v_m2
        · have ha_eq_y0 : a = y0 := inline_unique_of_shared_nb G hsat1 hnodiam hain hy0in ha_m2 hy0_m2
          subst ha_eq_y0
          have hca : c a = 0 := by
            dsimp only [c]; rw [dite_eq_right (fun h => h (Or.inl hain)), ite_eq_left ha_m2]
          have hib_ne_m2 : ib.val ≠ m - 2 := by
            intro h
            have hcb : c b = 3 := by dsimp only [c]; rw [dite_eq_left hbsp, ite_eq_right hib_ne_m1, ite_eq_left h]
            rw [hca, hcb] at hcab; exact absurd hcab (by decide)
          have hcb : c b = ⟨ib.val % 3, by omega⟩ := by
            dsimp only [c]; rw [dite_eq_left hbsp, ite_eq_right hib_ne_m1, ite_eq_right hib_ne_m2]
          rw [hca, hcb] at hcab
          have hib_mod : ib.val % 3 = 0 := (congrArg Fin.val hcab).symm
          rw [← hbe]
          refine no_short_path_inline_spine G hain.1 (fun h => by have := congrArg Fin.val (e'.injective h); dsimp at this; omega)
            hy0_m3 hy0_m2 (Or.inl hain) ?_ ?_ ?_ ?_
          · intro h; have := congrArg Fin.val (e'.injective h); dsimp at this; omega
          · intro h; have := congrArg Fin.val (e'.injective h); dsimp at this; omega
          · change ¬ H.Adj (e' ⟨m - 3, by omega⟩) (e' ib)
            rw [hcyc', mod_succ_eq_iff (by omega) ib.2, mod_succ_eq_iff ib.2 (by omega)]; dsimp; omega
          · change ¬ H.Adj (e' ⟨m - 2, by omega⟩) (e' ib)
            rw [hcyc', mod_succ_eq_iff (by omega) ib.2, mod_succ_eq_iff ib.2 (by omega)]; dsimp; omega
        · have hca : c a = 3 := by
            dsimp only [c]; rw [dite_eq_right (fun h => h (Or.inl hain)), ite_eq_right ha_m2]
          have hib_eq_m2 : ib.val = m - 2 := by
            by_contra hne
            have hcb : c b = ⟨ib.val % 3, by omega⟩ := by
              dsimp only [c]; rw [dite_eq_left hbsp, ite_eq_right hib_ne_m1, ite_eq_right hne]
            rw [hca, hcb] at hcab
            have := congrArg Fin.val hcab; dsimp at this; omega
          have hb_eq : ⟨b, hbsp⟩ = e' ⟨m - 2, by omega⟩ := by
            have : ib = ⟨m - 2, by omega⟩ := Fin.ext hib_eq_m2
            rw [← this]; simp [ib]
          rcases hain with ⟨hda, u, v, huv, hau, hav, huv_adj, hu3, hv3⟩
          have hu_sp := not_apex_of_deg_three G hu3
          have hv_sp := not_apex_of_deg_three G hv3
          have hdeg_m3 : G.degree (e' ⟨m - 3, by omega⟩).1 = 3 := by
            rcases hy0in with ⟨hdy0, a0, b0, hab0, hya0, hyb0, _, ha0_3, hb0_3⟩
            have hny0 := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy0) hab0 hya0 hyb0
            have hm : (e' ⟨m - 3, by omega⟩).1 ∈ ({a0, b0} : Finset V) := by
              rw [← hny0, mem_neighborFinset]; exact hy0_m3
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h <;> rw [h] <;> assumption
          have hdeg_m2 : G.degree (e' ⟨m - 2, by omega⟩).1 = 3 := by
            rcases hy0in with ⟨hdy0, a0, b0, hab0, hya0, hyb0, _, ha0_3, hb0_3⟩
            have hny0 := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy0) hab0 hya0 hyb0
            have hm : (e' ⟨m - 2, by omega⟩).1 ∈ ({a0, b0} : Finset V) := by
              rw [← hny0, mem_neighborFinset]; exact hy0_m2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h <;> rw [h] <;> assumption
          have hdeg_m1 : G.degree (e' ⟨m - 1, by omega⟩).1 ≤ 2 := by
            have hadj32 : G.Adj (e' ⟨m - 2, by omega⟩).1 (e' ⟨m - 3, by omega⟩).1 :=
              (hcyc' ⟨m - 2, by omega⟩ ⟨m - 3, by omega⟩).mpr (Or.inr (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
            have hadj21 : G.Adj (e' ⟨m - 2, by omega⟩).1 (e' ⟨m - 1, by omega⟩).1 :=
              (hcyc' ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩).mpr (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
            have hne13 : (e' ⟨m - 1, by omega⟩).1 ≠ (e' ⟨m - 3, by omega⟩).1 := by
              intro h; have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega
            exact deg_le_two_of_other_deg_three G hdeg3 hsat1 hdeg_m2 hadj32 hadj21 hdeg_m3 hne13
          have hnot_adj_m2 : ∀ z (hz3 : G.degree z = 3), G.Adj a z →
              ¬ G.Adj z (e' ⟨m - 2, by omega⟩).1 := by
            intro z hz3 haz hadjz
            let iz := e'.symm ⟨z, not_apex_of_deg_three G hz3⟩
            have hze : (e' iz).1 = z := by simp [iz]
            have hH : H.Adj (e' iz) (e' ⟨m - 2, by omega⟩) := by
              change G.Adj (e' iz).1 (e' ⟨m - 2, by omega⟩).1; rw [hze]; exact hadjz
            rw [hcyc', mod_succ_eq_iff iz.2 (by omega), mod_succ_eq_iff (by omega) iz.2] at hH
            have hiz_cases : iz.val = m - 3 ∨ iz.val = m - 1 := by dsimp at hH; omega
            rcases hiz_cases with h3 | h1
            · have hz_eq : z = (e' ⟨m - 3, by omega⟩).1 :=
                hze.symm.trans (congrArg (fun k => (e' k).1) (Fin.ext h3))
              have ha_eq : a = y0 := inline_unique_of_shared_nb G hsat1 hnodiam
                ⟨hda, u, v, huv, hau, hav, huv_adj, hu3, hv3⟩ hy0in (hz_eq ▸ haz) hy0_m3
              exact ha_m2 (ha_eq ▸ hy0_m2)
            · have hz_eq : z = (e' ⟨m - 1, by omega⟩).1 :=
                hze.symm.trans (congrArg (fun k => (e' k).1) (Fin.ext h1))
              rw [hz_eq] at hz3; omega
          have hb_val : b = (e' ⟨m - 2, by omega⟩).1 := congrArg Subtype.val hb_eq
          rw [hb_val]
          refine @no_short_path_inline_spine _ _ _ G _ a ⟨u, hu_sp⟩ ⟨v, hv_sp⟩ (e' ⟨m - 2, by omega⟩)
            hda (fun h => huv (congrArg Subtype.val h))
            hau hav (Or.inl ⟨hda, u, v, huv, hau, hav, huv_adj, hu3, hv3⟩) ?_ ?_
            (hnot_adj_m2 u hu3 hau) (hnot_adj_m2 v hv3 hav)
          · intro h; exact ha_m2 (by have h' := congrArg Subtype.val h; dsimp at h'; change G.Adj a (e' ⟨m - 2, by omega⟩).1; rw [h']; exact hau)
          · intro h; exact ha_m2 (by have h' := congrArg Subtype.val h; dsimp at h'; change G.Adj a (e' ⟨m - 2, by omega⟩).1; rw [h']; exact hav)
      by_cases hp : ¬ isApex G p
      · by_cases hq : ¬ isApex G q
        · let ip := e'.symm ⟨p, hp⟩
          let iq := e'.symm ⟨q, hq⟩
          have hip_m1 : ip.val ≠ m - 1 := fun h => hp4 (by dsimp only [c]; rw [dite_eq_left hp, ite_eq_left h])
          have hiq_m1 : iq.val ≠ m - 1 := fun h => hq4 (by dsimp only [c]; rw [dite_eq_left hq, ite_eq_left h])
          have hne_ij : ip ≠ iq := fun h => hpq (by have := congrArg (fun k => (e' k).1) h; simpa [ip, iq] using this)
          have hval_ne : ip.val ≠ iq.val := fun h => hne_ij (Fin.ext h)
          by_cases hip_m2 : ip.val = m - 2
          · exfalso
            have hiq_m2 : iq.val ≠ m - 2 := by omega
            have hcp : c p = 3 := by dsimp only [c]; rw [dite_eq_left hp, ite_eq_right hip_m1, ite_eq_left hip_m2]
            have hcq : c q = ⟨iq.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hq, ite_eq_right hiq_m1, ite_eq_right hiq_m2]
            rw [hcp, hcq] at hceq; have := congrArg Fin.val hceq; dsimp at this; omega
          · by_cases hiq_m2 : iq.val = m - 2
            · exfalso
              have hcp : c p = ⟨ip.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hp, ite_eq_right hip_m1, ite_eq_right hip_m2]
              have hcq : c q = 3 := by dsimp only [c]; rw [dite_eq_left hq, ite_eq_right hiq_m1, ite_eq_left hiq_m2]
              rw [hcp, hcq] at hceq; have := congrArg Fin.val hceq; dsimp at this; omega
            · have hcp : c p = ⟨ip.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hp, ite_eq_right hip_m1, ite_eq_right hip_m2]
              have hcq : c q = ⟨iq.val % 3, by omega⟩ := by dsimp only [c]; rw [dite_eq_left hq, ite_eq_right hiq_m1, ite_eq_right hiq_m2]
              rw [hcp, hcq] at hceq
              have hmod : ip.val % 3 = iq.val % 3 := congrArg Fin.val hceq
              have hpe : (e' ip).1 = p := by simp [ip]
              have hqe : (e' iq).1 = q := by simp [iq]
              rw [← hpe, ← hqe]
              refine no_short_path_spine_spine G (fun h => hne_ij (e'.injective h)) ?_ ?_
              · rw [hcyc', mod_succ_eq_iff ip.2 iq.2, mod_succ_eq_iff iq.2 ip.2]; omega
              · rintro w ⟨h1, h2⟩
                let iw := e'.symm w
                have hwe : e' iw = w := e'.apply_symm_apply w
                rw [← hwe] at h1 h2
                rw [hcyc', mod_succ_eq_iff ip.2 iw.2, mod_succ_eq_iff iw.2 ip.2] at h1
                rw [hcyc', mod_succ_eq_iff iw.2 iq.2, mod_succ_eq_iff iq.2 iw.2] at h2
                omega
        · push Not at hq
          have hqin : isInlineApex G q := hq.resolve_right (hno_leaf q)
          rw [SimpleGraph.edist_comm]
          exact hin_sp_dist q p hqin hp hceq.symm
      · by_cases hq : ¬ isApex G q
        · push Not at hp
          have hpin : isInlineApex G p := hp.resolve_right (hno_leaf p)
          exact hin_sp_dist p q hpin hq hceq
        · push Not at hp hq
          have hpin : isInlineApex G p := hp.resolve_right (hno_leaf p)
          have hqin : isInlineApex G q := hq.resolve_right (hno_leaf q)
          exact no_short_path_inline_inline G hsat1 hnodiam hpq hpin hqin

private lemma color_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (htri : ∀ v, G.degree v = 3 → ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v) :
    ∃ c : V → Fin 5, ∀ u v, u ≠ v → c u = c v →
      (if c u = 4 then (4 : ℕ∞) else (2 : ℕ∞)) < G.edist u v := by
  classical
  by_cases hcard5 : Fintype.card V ≤ 5
  · exact color_of_card_le_five G hcard5
  · push Not at hcard5
    by_cases hbarb : ∃ u v, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
        ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)
    · obtain ⟨u, v, huv, hu3, hv3, hnoc⟩ := hbarb
      exact color_barbell G hconn hdeg3 hsat1 htri huv hu3 hv3 hnoc
    · have hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
          ∃ w, G.Adj u w ∧ G.Adj v w := by
        intro u v huv hu3 hv3
        by_contra h
        push Not at h
        exact hbarb ⟨u, v, huv, hu3, hv3, fun w ⟨h1, h2⟩ => h w h1 h2⟩
      have hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
          ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2 := by
        intro u v huv hu3 hv3 y1 y2 huy1 hvy1 huy2 hvy2
        by_contra hne
        have h4 := card_le_four_of_diamond G hconn hdeg3 hsat1 huv hu3 hv3 hne huy1 hvy1 huy2 hvy2
        omega
      let H := G.induce {x : V | ¬ isApex G x}
      have hHconn : H.Connected := spine_connected G hconn
      have hHdeg : ∀ v : {x : V // ¬ isApex G x}, H.degree v ≤ 2 :=
        fun v => spine_deg_le_two G hdeg3 hsat1 htri v
      rcases connected_deg_le_two_path_or_cycle H hHconn hHdeg with ⟨e, hpath⟩ | ⟨hm3, e, hcyc⟩
      · exact color_connected_of_spine_path G hdeg3 hsat1 hcard5 hnodiam hnobarb e hpath
      · exact color_connected_of_spine_cycle G hdeg3 hsat1 hnodiam hnobarb hm3 e hcyc

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro V _ _ G _ hdeg3 hsat1 _ htri
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ c : {x : V // G.connectedComponentMk x = C} → Fin 5,
        ∀ u v, u ≠ v → c u = c v →
          (if c u = 4 then (4 : ℕ∞) else (2 : ℕ∞)) <
            (G.induce {x : V | G.connectedComponentMk x = C}).edist u v := by
    intro C
    let GC := G.induce {x : V | G.connectedComponentMk x = C}
    refine color_connected GC (connected_induce_component G C) ?_ ?_ ?_
    · intro v
      rw [degree_induce_component]
      exact hdeg3 v.1
    · intro v hv
      rw [degree_induce_component] at hv
      have hle : ((GC.neighborFinset v).filter (fun u => GC.degree u = 3)).card ≤
          ((G.neighborFinset v.1).filter (fun u => G.degree u = 3)).card := by
        refine Finset.card_le_card_of_injOn (fun u => u.1) ?_ ?_
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset] at hu
          rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset]
          exact ⟨hu.1, by rw [← degree_induce_component]; exact hu.2⟩
        · intro u1 _ u2 _ h; exact Subtype.ext h
      exact le_trans hle (hsat1 v.1 hv)
    · intro v hv
      rw [degree_induce_component] at hv
      obtain ⟨x, y, hvx, hxy, hyv⟩ := htri v.1 hv
      have hxC : G.connectedComponentMk x = C :=
        (ConnectedComponent.eq.mpr hvx.reachable.symm).trans v.2
      have hyC : G.connectedComponentMk y = C :=
        (ConnectedComponent.eq.mpr hyv.reachable).trans v.2
      exact ⟨⟨x, hxC⟩, ⟨y, hyC⟩, hvx, hxy, hyv⟩
  choose cC hcC using hcomp
  refine ⟨fun v => cC (G.connectedComponentMk v) ⟨v, rfl⟩, fun u v huv hceq => ?_⟩
  by_cases hsame : G.connectedComponentMk u = G.connectedComponentMk v
  · let C := G.connectedComponentMk u
    let u' : {x : V // G.connectedComponentMk x = C} := ⟨u, rfl⟩
    let v' : {x : V // G.connectedComponentMk x = C} := ⟨v, hsame.symm⟩
    have hneq' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
    have hceq' : cC C u' = cC C v' := by
      have hrew : ∀ (C' : G.ConnectedComponent) (h : C' = C) (hv' : G.connectedComponentMk v = C'),
          cC C' ⟨v, hv'⟩ = cC C ⟨v, hv'.trans h⟩ := by
        rintro _ rfl _; rfl
      exact hceq.trans (hrew (G.connectedComponentMk v) hsame.symm rfl)
    have hlt := hcC C u' v' hneq' hceq'
    rw [induce_edist_eq] at hlt
    exact hlt
  · have htop : G.edist u v = ⊤ := by
      by_contra h
      obtain ⟨p, _⟩ := G.exists_walk_of_edist_ne_top h
      exact hsame (ConnectedComponent.eq.mpr p.reachable)
    rw [htop]
    split_ifs <;> decide
