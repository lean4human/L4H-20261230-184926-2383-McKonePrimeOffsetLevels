import Mathlib
import Target

theorem McKone.count {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (hc : G.Connected) (k : ℕ)
    (hk : ∀ v, v ≠ r → {w | G.dist r w = G.dist r v}.ncard = k) : k ∣ n - 1 := by
  classical
  have h1 : (Finset.univ.erase r).card = n - 1 := by simp
  have h2 := Finset.card_eq_sum_card_fiberwise (f := fun v => G.dist r v)
    (s := Finset.univ.erase r) (t := (Finset.univ.erase r).image (fun v => G.dist r v))
    (fun a ha => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha)))
  have h3 : ∀ b ∈ (Finset.univ.erase r).image (fun v => G.dist r v),
      ((Finset.univ.erase r).filter (fun a => G.dist r a = b)).card = k := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have hvr : v ≠ r := by simpa using hv
    rw [← hk v hvr, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Finset.coe_filter, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      intro hx
      rw [hx, SimpleGraph.dist_self] at h
      have := hc.pos_dist_of_ne (Ne.symm hvr)
      omega
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, h1] at h2
  exact Dvd.intro_left _ h2.symm

theorem McKone.dichotomy {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (hG : G.IsTree)
    (hp : Nat.Prime (n - 1))
    (hE : ∀ i j : ℕ, 0 < i → 0 < j →
      ({v | G.dist r v = i} : Set (Fin n)).Nonempty → ({v | G.dist r v = j} : Set (Fin n)).Nonempty →
      ({v | G.dist r v = i} : Set (Fin n)).ncard = ({v | G.dist r v = j} : Set (Fin n)).ncard) :
    (∀ v, v ≠ r → G.Adj r v) ∨ Function.Injective (fun v => G.dist r v) := by
  have hc := hG.connected
  have hn : 3 ≤ n := by have := hp.two_le; omega
  obtain ⟨v0, hv0⟩ : ∃ v0 : Fin n, v0 ≠ r := by
    by_cases h : r.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩
  obtain ⟨w, hw⟩ : ∃ w, G.Adj r w := by
    obtain ⟨p⟩ := hc.preconnected r v0
    cases p with
    | nil => exact absurd rfl hv0
    | cons h _ => exact ⟨_, h⟩
  have hw1 : G.dist r w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw
  have hk : ∀ v, v ≠ r → ({x | G.dist r x = G.dist r v} : Set (Fin n)).ncard
      = ({x | G.dist r x = 1} : Set (Fin n)).ncard := by
    intro v hv
    exact hE _ 1 (hc.pos_dist_of_ne (Ne.symm hv)) Nat.one_pos ⟨v, rfl⟩ ⟨w, hw1⟩
  have hdvd := McKone.count G r hc _ hk
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · right
    intro a b hab
    have hab' : G.dist r a = G.dist r b := hab
    by_cases ha : a = r
    · rw [ha, SimpleGraph.dist_self] at hab'
      rw [ha]
      exact (hc.dist_eq_zero_iff.mp hab'.symm)
    · have h2 := hk a ha
      rw [h1] at h2
      obtain ⟨c, hc'⟩ := Set.ncard_eq_one.mp h2
      have h3 : a ∈ ({x | G.dist r x = G.dist r a} : Set (Fin n)) := rfl
      have h4 : b ∈ ({x | G.dist r x = G.dist r a} : Set (Fin n)) := hab'.symm
      rw [hc'] at h3 h4
      rw [Set.mem_singleton_iff.mp h3, Set.mem_singleton_iff.mp h4]
  · left
    have hsub : ({x | G.dist r x = 1} : Set (Fin n)) ⊆ ({r}ᶜ : Set (Fin n)) := by
      intro x hx hxr
      rw [Set.mem_singleton_iff.mp hxr, Set.mem_ofPred_eq, SimpleGraph.dist_self] at hx
      omega
    have hcard : ({r}ᶜ : Set (Fin n)).ncard = n - 1 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, h1])
    intro v hv
    have : v ∈ ({r}ᶜ : Set (Fin n)) := hv
    rw [← heq] at this
    exact SimpleGraph.dist_eq_one_iff_adj.mp this

theorem McKone.classEq {n : ℕ} {G H : SimpleGraph (Fin n)} {r r' : Fin n} (e : G ≃g H)
    (he : e r = r') :
    ({x | ∃ f : G ≃g x.1, f r = x.2} : Set (SimpleGraph (Fin n) × Fin n))
      = {x | ∃ f : H ≃g x.1, f r' = x.2} := by
  ext x
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.trans f, ?_⟩
    rw [← he, ← hf]
    simp
  · rintro ⟨f, hf⟩
    refine ⟨e.trans f, ?_⟩
    rw [← hf, ← he]
    simp

def McKone.star (m : ℕ) : SimpleGraph (Fin (m + 3)) :=
  SimpleGraph.fromRel (fun u v : Fin (m + 3) => u = 0 ∨ v = 0)

theorem McKone.star_adj (m : ℕ) (u v : Fin (m + 3)) :
    (McKone.star m).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  unfold McKone.star
  rw [SimpleGraph.fromRel_adj]
  tauto

theorem McKone.star_connected (m : ℕ) : (McKone.star m).Connected := by
  have h0 : ∀ u : Fin (m + 3), (McKone.star m).Reachable u 0 := by
    intro u
    by_cases hu : u = 0
    · rw [hu]
    · exact SimpleGraph.Adj.reachable ((McKone.star_adj m u 0).mpr ⟨hu, Or.inr rfl⟩)
  exact ⟨fun u v => (h0 u).trans (h0 v).symm⟩

theorem McKone.star_isolated (m : ℕ) (H : SimpleGraph (Fin (m + 3))) (hH : H ≤ McKone.star m)
    (x : Fin (m + 3)) (hx : x ≠ 0) (hx0 : ¬ H.Adj x 0) (y : Fin (m + 3))
    (hr : H.Reachable x y) : y = x := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons h _ =>
    exfalso
    have h' := (McKone.star_adj m _ _).mp (hH h)
    rcases h'.2 with h2 | h2
    · exact hx h2
    · rw [h2] at h
      exact hx0 h

theorem McKone.star_acyclic (m : ℕ) : (McKone.star m).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rw [SimpleGraph.isBridge_iff]
  intro hr
  have h' := (McKone.star_adj m _ _).mp hvw
  rcases h'.2 with h2 | h2
  · have hw : w ≠ 0 := by rw [← h2]; exact Ne.symm h'.1
    have := McKone.star_isolated m _ (SimpleGraph.deleteEdges_le _) w hw
      (by rw [SimpleGraph.deleteEdges_adj]; rintro ⟨_, h3⟩; apply h3; rw [h2]; simp [Sym2.eq_swap]) v hr.symm
    exact h'.1 this
  · have hv : v ≠ 0 := by rw [← h2]; exact h'.1
    have := McKone.star_isolated m _ (SimpleGraph.deleteEdges_le _) v hv
      (by rw [SimpleGraph.deleteEdges_adj]; rintro ⟨_, h3⟩; apply h3; rw [h2]; simp) w hr
    exact h'.1 this.symm

theorem McKone.star_isTree (m : ℕ) : (McKone.star m).IsTree :=
  ⟨McKone.star_connected m, McKone.star_acyclic m⟩

theorem McKone.star_equal (m : ℕ) : mcKoneEqual (McKone.star m) 0 := by
  have key : ∀ i : ℕ, 0 < i → (mcKoneLevel (McKone.star m) 0 i).Nonempty → i = 1 := by
    rintro i hi ⟨v, hv⟩
    have hv' : (McKone.star m).dist 0 v = i := hv
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, SimpleGraph.dist_self] at hv'
      omega
    rw [← hv']
    exact SimpleGraph.dist_eq_one_iff_adj.mpr ((McKone.star_adj m 0 v).mpr ⟨Ne.symm hv0, Or.inl rfl⟩)
  intro i j hi hj hni hnj
  rw [key i hi hni, key j hj hnj]

theorem McKone.star_iso {m : ℕ} (G : SimpleGraph (Fin (m + 3))) (r : Fin (m + 3)) (hG : G.IsTree)
    (h : ∀ v, v ≠ r → G.Adj r v) : ∃ e : G ≃g McKone.star m, e r = 0 := by
  have hadj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = r ∨ v = r) := by
    intro u v
    constructor
    · intro huv
      refine ⟨huv.ne, ?_⟩
      by_contra hcon
      push Not at hcon
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr (h u hcon.1)
      have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr (h v hcon.2)
      exact hG.dist_ne_of_adj r huv (h1.trans h2.symm)
    · rintro ⟨hne, rfl | rfl⟩
      · exact h v (Ne.symm hne)
      · exact (h u hne).symm
  refine ⟨⟨Equiv.swap r 0, ?_⟩, Equiv.swap_apply_left r 0⟩
  intro u v
  rw [McKone.star_adj, hadj]
  have h0 : ∀ x : Fin (m + 3), Equiv.swap r 0 x = 0 ↔ x = r := by
    intro x
    rw [← Equiv.eq_symm_apply]
    simp
  rw [h0, h0, (Equiv.swap r 0).injective.ne_iff]

theorem McKone.dist_lt {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected) (r v : Fin n) :
    G.dist r v < n := by
  obtain ⟨p, hp, hl⟩ := hc.exists_path_of_dist r v
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  omega

theorem McKone.adj_of_succ {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (hG : G.IsTree)
    (hinj : Function.Injective (fun v => G.dist r v)) (u v : Fin n)
    (h : G.dist r u + 1 = G.dist r v) : G.Adj u v := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist v r
  rw [SimpleGraph.dist_comm] at hp
  cases p with
  | nil =>
    rw [SimpleGraph.dist_self] at h
    omega
  | cons hvw q =>
    rename_i w
    have h1 : G.dist r w ≤ q.length := by
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    have h2 := hG.dist_eq_dist_add_one_of_adj r hvw
    have h3 : G.dist r w = G.dist r u := by omega
    have h4 : w = u := hinj h3
    rw [h4] at hvw
    exact hvw.symm

theorem McKone.path_iso {m : ℕ} (G : SimpleGraph (Fin (m + 3))) (r : Fin (m + 3)) (hG : G.IsTree)
    (hinj : Function.Injective (fun v => G.dist r v)) :
    ∃ e : G ≃g SimpleGraph.pathGraph (m + 3), e r = 0 := by
  have hf : Function.Injective
      (fun v : Fin (m + 3) => (⟨G.dist r v, McKone.dist_lt G hG.connected r v⟩ : Fin (m + 3))) := by
    intro a b hab
    exact hinj (congrArg Fin.val hab)
  refine ⟨⟨Equiv.ofBijective _ hf.bijective_of_finite, ?_⟩, ?_⟩
  · intro u v
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · rintro (h | h)
      · exact McKone.adj_of_succ G r hG hinj u v h
      · exact (McKone.adj_of_succ G r hG hinj v u h).symm
    · intro huv
      have := hG.dist_eq_dist_add_one_of_adj r huv
      simp only [Equiv.ofBijective_apply]
      omega
  · apply Fin.ext
    simp

theorem McKone.path_walk_le (k : ℕ) {u v : Fin k} (p : (SimpleGraph.pathGraph k).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    have := SimpleGraph.pathGraph_adj.mp h
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem McKone.path_dist_le (m : ℕ) (k : ℕ) (hk : k < m + 3) :
    (SimpleGraph.pathGraph (m + 3)).dist 0 ⟨k, hk⟩ ≤ k := by
  induction k with
  | zero =>
    have : (⟨0, hk⟩ : Fin (m + 3)) = 0 := rfl
    rw [this, SimpleGraph.dist_self]
  | succ k ih =>
    have h1 := ih (by omega)
    have hcn : (SimpleGraph.pathGraph (m + 3)).Connected :=
      SimpleGraph.connected_pathGraph_add_one (m + 2)
    have h2 := hcn.dist_triangle
      (u := 0) (v := ⟨k, by omega⟩) (w := ⟨k + 1, hk⟩)
    have h3 : (SimpleGraph.pathGraph (m + 3)).dist ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
    omega

theorem McKone.path_dist (m : ℕ) (v : Fin (m + 3)) :
    (SimpleGraph.pathGraph (m + 3)).dist 0 v = v.val := by
  apply le_antisymm
  · exact McKone.path_dist_le m v.val v.isLt
  · have hcn : (SimpleGraph.pathGraph (m + 3)).Connected :=
      SimpleGraph.connected_pathGraph_add_one (m + 2)
    obtain ⟨p, hp⟩ := hcn.exists_walk_length_eq_dist 0 v
    have := McKone.path_walk_le (m + 3) p
    rw [← hp]
    simpa using this

theorem McKone.path_equal (m : ℕ) : mcKoneEqual (SimpleGraph.pathGraph (m + 3)) 0 := by
  have key : ∀ i : ℕ, (mcKoneLevel (SimpleGraph.pathGraph (m + 3)) 0 i).Nonempty →
      (mcKoneLevel (SimpleGraph.pathGraph (m + 3)) 0 i).ncard = 1 := by
    rintro i ⟨v, hv⟩
    have hv' : (SimpleGraph.pathGraph (m + 3)).dist 0 v = i := hv
    rw [McKone.path_dist] at hv'
    have : mcKoneLevel (SimpleGraph.pathGraph (m + 3)) 0 i = {v} := by
      ext x
      show (SimpleGraph.pathGraph (m + 3)).dist 0 x = i ↔ x ∈ ({v} : Set (Fin (m + 3)))
      rw [McKone.path_dist, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [this, Set.ncard_singleton]
  intro i j _ _ hni hnj
  rw [key i hni, key j hnj]

theorem McKone.classes_ne (m : ℕ) :
    ({x | ∃ f : McKone.star m ≃g x.1, f 0 = x.2} : Set (SimpleGraph (Fin (m + 3)) × Fin (m + 3)))
      ≠ {x | ∃ f : SimpleGraph.pathGraph (m + 3) ≃g x.1, f 0 = x.2} := by
  intro heq
  have hmem : ((McKone.star m, 0) : SimpleGraph (Fin (m + 3)) × Fin (m + 3)) ∈
      ({x | ∃ f : McKone.star m ≃g x.1, f 0 = x.2} :
        Set (SimpleGraph (Fin (m + 3)) × Fin (m + 3))) := ⟨SimpleGraph.Iso.refl, rfl⟩
  rw [heq] at hmem
  obtain ⟨e, he⟩ := hmem
  have he0 : e 0 = 0 := he
  have key : ∀ x : Fin (m + 3), x ≠ 0 → (e.symm x).val = 1 := by
    intro x hx
    have h1 : (McKone.star m).Adj (e 0) (e (e.symm x)) := by
      rw [he0, RelIso.apply_symm_apply]
      exact (McKone.star_adj m 0 x).mpr ⟨Ne.symm hx, Or.inl rfl⟩
    have h2 := SimpleGraph.pathGraph_adj.mp (e.map_rel_iff.mp h1)
    simp only [Fin.val_zero] at h2
    omega
  have h1 := key ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)
  have h2 := key ⟨2, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)
  have h3 : e.symm ⟨1, by omega⟩ = e.symm ⟨2, by omega⟩ := Fin.ext (h1.trans h2.symm)
  have h4 := congrArg Fin.val (e.symm.injective h3)
  simp at h4

theorem McKone.classes_eq (m : ℕ) (hp : Nat.Prime (m + 3 - 1)) :
    mcKoneClasses (m + 3) =
      {({x | ∃ f : McKone.star m ≃g x.1, f 0 = x.2} :
          Set (SimpleGraph (Fin (m + 3)) × Fin (m + 3))),
        {x | ∃ f : SimpleGraph.pathGraph (m + 3) ≃g x.1, f 0 = x.2}} := by
  ext s
  constructor
  · rintro ⟨G, r, hT, hE, rfl⟩
    rcases McKone.dichotomy G r hT hp hE with h | h
    · obtain ⟨e, he⟩ := McKone.star_iso G r hT h
      exact Or.inl (McKone.classEq e he)
    · obtain ⟨e, he⟩ := McKone.path_iso G r hT h
      exact Or.inr (McKone.classEq e he)
  · rintro (rfl | rfl)
    · exact ⟨McKone.star m, 0, McKone.star_isTree m, McKone.star_equal m, rfl⟩
    · exact ⟨SimpleGraph.pathGraph (m + 3), 0, SimpleGraph.isTree_pathGraph_add_one (m + 2),
        McKone.path_equal m, rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := hp.two_le; omega⟩
  unfold mcKoneCount
  rw [McKone.classes_eq m hp]
  exact Set.ncard_pair (McKone.classes_ne m)
