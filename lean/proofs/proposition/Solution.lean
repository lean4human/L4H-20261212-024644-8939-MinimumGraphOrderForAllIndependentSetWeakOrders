import Target

open Finset
open scoped BigOperators

private def IndependentOrder.independent {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

private noncomputable def IndependentOrder.count {V : Type*} (G : SimpleGraph V) (r : ℕ) : ℕ :=
  Nat.card {S : Finset V // S.card = r ∧ IndependentOrder.independent G S}

private def IndependentOrder.localOK {P C : Type*} (S : Finset (P × C)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y

-- Choose the occupied cliques, then one vertex from each chosen clique.
private theorem IndependentOrder.local_count (p t r : ℕ) :
    Nat.card {S : Finset (Fin p × Fin t) // S.card = r ∧ IndependentOrder.localOK S} =
      p.choose r * t ^ r := by
  classical
  let parts := (univ : Finset (Fin p)).powersetCard r
  let B := {S : Finset (Fin p × Fin t) // S.card = r ∧ IndependentOrder.localOK S}
  have hproj (s : B) : s.val.image Prod.fst ∈ parts := by
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_image_of_injOn (show Set.InjOn Prod.fst (↑s.val : Set _) from
      fun _ hx _ hy h => s.property.2 _ hx _ hy h), s.property.1]
  let mk (a : ↥parts) (f : ↥a.val → Fin t) :=
    univ.map (show ↥a.val ↪ Fin p × Fin t from ⟨fun x => (x.val,f x),
      fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩)
  have hmk_card (a : ↥parts) (f : ↥a.val → Fin t) : (mk a f).card = r := by
    simp only [mk, card_map, card_univ, Fintype.card_coe]
    exact (mem_powersetCard.mp a.property).2
  have hmk_ok (a : ↥parts) (f : ↥a.val → Fin t) : IndependentOrder.localOK (mk a f) := by
    intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    have hij : i = j := Subtype.ext h
    subst j
    rfl
  let build (af : Σ a : ↥parts, ↥a.val → Fin t) : B :=
    ⟨mk af.1 af.2, hmk_card _ _, hmk_ok _ _⟩
  have proj_mk (a : ↥parts) (f : ↥a.val → Fin t) : (mk a f).image Prod.fst = a := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hy
      exact i.property
    · intro hx
      exact mem_image.mpr ⟨(x,f ⟨x,hx⟩), mem_map.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩,rfl⟩
  have hbi : Function.Bijective build := by
    constructor
    · rintro ⟨a,f⟩ ⟨b,g⟩ h
      have h' : mk a f = mk b g := congrArg Subtype.val h
      have hab : a = b := Subtype.ext ((proj_mk a f).symm.trans
        ((congrArg (fun s => s.image Prod.fst) h').trans (proj_mk b g)))
      subst b
      suffices hfg : f = g by subst g; rfl
      funext i
      have hi : (i.val,f i) ∈ mk a g := h' ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨j,_,hj⟩ := mem_map.mp hi
      have hji : j = i := Subtype.ext (congrArg Prod.fst hj)
      subst j
      exact (congrArg Prod.snd hj).symm
    · intro s
      let a : ↥parts := ⟨s.val.image Prod.fst, hproj s⟩
      have hchoose (x : ↥a.val) : ∃ y : Fin p × Fin t, y ∈ s.val ∧ y.1 = x.val :=
        mem_image.mp x.property
      let f (x : ↥a.val) := (Classical.choose (hchoose x)).2
      refine ⟨⟨a,f⟩, Subtype.ext (Finset.ext fun x => ?_)⟩
      change x ∈ mk a f ↔ x ∈ s.val
      constructor
      · intro hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        have hy := Classical.choose_spec (hchoose i)
        change (i.val,f i) ∈ s.val
        rw [show (i.val,f i) = Classical.choose (hchoose i) from Prod.ext hy.2.symm rfl]
        exact hy.1
      · intro hx
        let i : ↥a.val := ⟨x.1, mem_image_of_mem _ hx⟩
        have hy := Classical.choose_spec (hchoose i)
        have hyx := s.property.2 _ hy.1 _ hx hy.2
        refine mem_map.mpr ⟨i,mem_univ _,?_⟩
        change (i.val,f i) = x
        have hsecond := congrArg Prod.snd hyx
        exact Prod.ext rfl hsecond
  have hcard := Nat.card_congr (Equiv.ofBijective build hbi)
  change Nat.card B = _
  rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hh (a : ↥parts) : a.val.card = r := (mem_powersetCard.mp a.property).2
  simp [hh, parts, card_powersetCard, Nat.mul_comm]

private def IndependentOrder.joinGraph {B : Type*} {V : B → Type*}
    (P : ∀ b, V b → ℕ) : SimpleGraph (Sigma V) where
  Adj x y := x ≠ y ∧ (x.1 ≠ y.1 ∨ P x.1 x.2 = P y.1 y.2)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.imp Ne.symm Eq.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def IndependentOrder.fiber {B : Type*} (V : B → Type*) (b : B) : V b ↪ Sigma V :=
  ⟨Sigma.mk b, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

private theorem IndependentOrder.mem_same_block {B : Type*} {V : B → Type*}
    {P : ∀ b, V b → ℕ} {S : Finset (Sigma V)}
    (hS : IndependentOrder.independent (IndependentOrder.joinGraph P) S)
    {u v : Sigma V} (hu : u ∈ S) (hv : v ∈ S) : u.1 = v.1 := by
  by_contra h
  exact hS _ hu _ hv ⟨fun he => h (congrArg Sigma.fst he), Or.inl h⟩

private theorem IndependentOrder.independent_fiber {B : Type*} {V : B → Type*}
    {P : ∀ b, V b → ℕ} (b : B) (S : Finset (V b)) :
    IndependentOrder.independent (IndependentOrder.joinGraph P)
      (S.map (IndependentOrder.fiber V b)) ↔
      ∀ x ∈ S, ∀ y ∈ S, P b x = P b y → x = y := by
  constructor
  · intro h x hx y hy he
    by_contra hne
    apply h _ (mem_map.mpr ⟨x,hx,rfl⟩) _ (mem_map.mpr ⟨y,hy,rfl⟩)
    exact ⟨fun hab => hne ((IndependentOrder.fiber V b).injective hab), Or.inr he⟩
  · intro h x hx y hy ha
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    rcases ha.2 with hne | he
    · exact hne rfl
    · exact ha.1 (congrArg (IndependentOrder.fiber V b) (h u hu v hv he))

private theorem IndependentOrder.independent_decompose {B : Type*} {V : B → Type*}
    [∀ b, Fintype (V b)] {P : ∀ b, V b → ℕ} {S : Finset (Sigma V)}
    (hS : IndependentOrder.independent (IndependentOrder.joinGraph P) S) (hne : S.Nonempty) :
    ∃ (b : B) (T : Finset (V b)), T.map (IndependentOrder.fiber V b) = S := by
  classical
  obtain ⟨u,hu⟩ := hne
  refine ⟨u.1, univ.filter (fun x => IndependentOrder.fiber V u.1 x ∈ S), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hv).2
  · intro hx
    have hb := IndependentOrder.mem_same_block hS hu hx
    obtain ⟨c,y⟩ := x
    change u.1 = c at hb
    subst c
    exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

private abbrev IndependentOrder.Block {m : ℕ} (c : Fin (m + 1) → ℕ) :=
  Σ j : Fin (m + 1), Fin (c j)

private abbrev IndependentOrder.Vertex {m : ℕ} (c : Fin (m + 1) → ℕ) (t : ℕ) :=
  Σ b : IndependentOrder.Block c, Fin (b.1.val + 1) × Fin t

private def IndependentOrder.graph {m : ℕ} (c : Fin (m + 1) → ℕ) (t : ℕ) :
    SimpleGraph (IndependentOrder.Vertex c t) :=
  IndependentOrder.joinGraph (fun _ x => x.1.val)

private theorem IndependentOrder.fiber_ok {m t : ℕ} {c : Fin (m + 1) → ℕ}
    (b : IndependentOrder.Block c) (T : Finset (Fin (b.1.val + 1) × Fin t)) :
    IndependentOrder.independent (IndependentOrder.graph c t)
      (T.map (IndependentOrder.fiber (fun b => Fin (b.1.val + 1) × Fin t) b)) ↔
      IndependentOrder.localOK T := by
  rw [IndependentOrder.graph, IndependentOrder.independent_fiber]
  exact ⟨fun h x hx y hy hxy => h x hx y hy (congrArg Fin.val hxy),
    fun h x hx y hy hxy => h x hx y hy (Fin.ext hxy)⟩

private theorem IndependentOrder.graph_count {m : ℕ}
    (c : Fin (m + 1) → ℕ) (t r : ℕ) (hr : 0 < r) :
    IndependentOrder.count (IndependentOrder.graph c t) r =
      ∑ j : Fin (m + 1), c j * ((j.val + 1).choose r * t ^ r) := by
  classical
  let V (b : IndependentOrder.Block c) := Fin (b.1.val + 1) × Fin t
  let B := {S : Finset (IndependentOrder.Vertex c t) //
    S.card = r ∧ IndependentOrder.independent (IndependentOrder.graph c t) S}
  let L (b : IndependentOrder.Block c) :=
    {T : Finset (V b) // T.card = r ∧ IndependentOrder.localOK T}
  let build (p : Σ b, L b) : B :=
    ⟨p.2.val.map (IndependentOrder.fiber V p.1),
      by rw [card_map, p.2.property.1], (IndependentOrder.fiber_ok _ _).mpr p.2.property.2⟩
  have hbi : Function.Bijective build := by
    constructor
    · rintro ⟨b,s⟩ ⟨d,q⟩ h
      have hh : s.val.map (IndependentOrder.fiber V b) =
          q.val.map (IndependentOrder.fiber V d) := congrArg Subtype.val h
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.val.card by rw [s.property.1]; exact hr)
      have hmem : IndependentOrder.fiber V b x ∈ q.val.map (IndependentOrder.fiber V d) :=
        hh ▸ mem_map.mpr ⟨x,hx,rfl⟩
      obtain ⟨y,_,hy⟩ := mem_map.mp hmem
      have hbd : d = b := congrArg Sigma.fst hy
      subst d
      have heq : s = q := Subtype.ext (map_inj.mp hh)
      subst q
      rfl
    · intro s
      have hne : s.val.Nonempty := card_pos.mp (show 0 < s.val.card by rw [s.property.1]; exact hr)
      obtain ⟨b,T,hT⟩ := IndependentOrder.independent_decompose s.property.2 hne
      have hTcard : T.card = r := by rw [← card_map (IndependentOrder.fiber V b) (s := T), hT, s.property.1]
      refine ⟨⟨b,⟨T,hTcard,?_⟩⟩, Subtype.ext hT⟩
      apply (IndependentOrder.fiber_ok b T).mp
      rw [hT]
      exact s.property.2
  have hcard := Nat.card_congr (Equiv.ofBijective build hbi)
  change Nat.card B = _
  rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_sigma]
  have hL (b : IndependentOrder.Block c) : Fintype.card (L b) =
      (b.1.val + 1).choose r * t ^ r :=
    Nat.card_eq_fintype_card.symm.trans (IndependentOrder.local_count _ _ _)
  simp [hL, sum_const, Nat.mul_comm]

private theorem IndependentOrder.graph_bound {m : ℕ}
    (c : Fin (m + 1) → ℕ) (t : ℕ) (S : Finset (IndependentOrder.Vertex c t))
    (hS : IndependentOrder.independent (IndependentOrder.graph c t) S) :
    S.card ≤ m + 1 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨b,T,hT⟩ := IndependentOrder.independent_decompose hS hne
    have hOK : IndependentOrder.localOK T := (IndependentOrder.fiber_ok _ _).mp (hT.symm ▸ hS)
    have hinj : Set.InjOn Prod.fst (↑T : Set _) := fun _ hx _ hy h => hOK _ hx _ hy h
    rw [← hT, card_map, ← card_image_of_injOn hinj]
    exact (card_le_univ _).trans (by have hb := b.1.isLt; simp; omega)
  · simp [not_nonempty_iff_eq_empty.mp hne]

private def IndependentOrder.width (m : ℕ) : ℕ := (m + 1)^2 * 2^(m + 1) + 1

private def IndependentOrder.layer (m : ℕ) (rank : ℕ → ℕ) (j : ℕ) : ℕ :=
  rank j * IndependentOrder.width m ^ j -
    ∑ k : Fin j, IndependentOrder.layer m rank k.val * (m - k.val + 1).choose (m - j + 1)
termination_by j

private theorem IndependentOrder.layer_eq (m : ℕ) (rank : ℕ → ℕ) (j : ℕ) :
    IndependentOrder.layer m rank j = rank j * IndependentOrder.width m ^ j -
      ∑ k : Fin j, IndependentOrder.layer m rank k.val * (m - k.val + 1).choose (m - j + 1) := by
  rw [IndependentOrder.layer]

private theorem IndependentOrder.layer_le (m : ℕ) (rank : ℕ → ℕ) (j : ℕ) :
    IndependentOrder.layer m rank j ≤ rank j * IndependentOrder.width m ^ j := by
  rw [IndependentOrder.layer_eq]
  exact Nat.sub_le _ _

private theorem IndependentOrder.layer_sum (m : ℕ) (rank : ℕ → ℕ)
    (hrank : ∀ k ≤ m, 1 ≤ rank k ∧ rank k ≤ m+1) (j : ℕ) (hj : j ≤ m) :
    (∑ k : Fin j, IndependentOrder.layer m rank k.val * (m-k.val+1).choose (m-j+1)) +
      IndependentOrder.layer m rank j = rank j * IndependentOrder.width m ^ j := by
  let t := IndependentOrder.width m
  have ht : 0 < t := by simp [t, IndependentOrder.width]
  rw [IndependentOrder.layer_eq]
  apply Nat.add_sub_of_le
  cases j with
  | zero => simp
  | succ j =>
    have hterm (k : Fin (j+1)) :
        IndependentOrder.layer m rank k.val * (m-k.val+1).choose (m-(j+1)+1)
          ≤ (m+1) * t^j * 2^(m+1) := by
      have hk₁ : k.val ≤ j := by omega
      have hk₂ : k.val ≤ m := by omega
      exact Nat.mul_le_mul
        ((IndependentOrder.layer_le m rank _).trans
          (Nat.mul_le_mul (hrank _ hk₂).2 (Nat.pow_le_pow_right ht hk₁)))
        ((Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    calc
      _ ≤ ∑ _k : Fin (j+1), (m+1) * t^j * 2^(m+1) := sum_le_sum (fun k _ => hterm k)
      _ = (j+1) * ((m+1) * t^j * 2^(m+1)) := by simp [sum_const]
      _ ≤ (m+1) * ((m+1) * t^j * 2^(m+1)) := Nat.mul_le_mul_right _ (by omega)
      _ = ((m+1)^2 * 2^(m+1)) * t^j := by ring
      _ ≤ t * t^j := Nat.mul_le_mul_right _ (by simp [t, IndependentOrder.width])
      _ = t^(j+1) := by rw [pow_succ t j, Nat.mul_comm]
      _ ≤ rank (j+1) * t^(j+1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (t^(j+1)) (hrank _ hj).1

private def IndependentOrder.weakCopies (m : ℕ) (rank : ℕ → ℕ) (j : Fin (m+1)) : ℕ :=
  IndependentOrder.layer m rank (m - j.val)

private theorem IndependentOrder.exact_count (m : ℕ) (rank : ℕ → ℕ)
    (hrank : ∀ k ≤ m, 1 ≤ rank k ∧ rank k ≤ m+1) (j : Fin (m+1)) :
    IndependentOrder.count
      (IndependentOrder.graph (IndependentOrder.weakCopies m rank) (IndependentOrder.width m))
      (j.val+1) = rank (m-j.val) * IndependentOrder.width m ^ (m+1) := by
  classical
  let t := IndependentOrder.width m
  let a := m - j.val
  have hj := j.isLt
  have ha : a ≤ m := by omega
  have haj : (m-a)+1 = j.val+1 := by omega
  let F (k : ℕ) :=
    IndependentOrder.layer m rank k * (m-k+1).choose (m-a+1)
  rw [IndependentOrder.graph_count _ _ _ (by omega)]
  have hsum : (∑ k : Fin (m+1),
      IndependentOrder.weakCopies m rank k * ((k.val+1).choose (j.val+1) * t^(j.val+1))) =
      (∑ k : Fin (m+1), F k.val) * t^(j.val+1) := by
    rw [sum_mul]
    refine Fintype.sum_equiv ({ toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev } : Fin (m+1) ≃ Fin (m+1)) _ _ ?_
    intro x
    have hx := x.isLt
    have hrev : x.rev.val = m - x.val := by simp [Fin.val_rev]
    change _ = F x.rev.val * t^(j.val+1)
    simp only [F, IndependentOrder.weakCopies, hrev, haj, Nat.mul_assoc]
    rw [show m - (m - x.val) = x.val by omega]
  change _ = rank a * t^(m+1)
  rw [hsum, Fin.sum_univ_eq_sum_range]
  have hzero (k : ℕ) (hk : k ∈ range (m+1)) (hka : k ∉ range (a+1)) : F k = 0 := by
    simp only [mem_range] at hk hka
    simp [F, Nat.choose_eq_zero_of_lt (show m-k+1 < m-a+1 by omega)]
  have heq : (∑ k ∈ range (a+1), F k) = ∑ k ∈ range (m+1), F k :=
    sum_subset (range_mono (by omega)) hzero
  rw [← heq, sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have hdiag : F a = IndependentOrder.layer m rank a := by simp [F]
  rw [hdiag]
  have hrec := IndependentOrder.layer_sum m rank hrank a ha
  change (∑ k : Fin a, F k.val) + IndependentOrder.layer m rank a = rank a * t^a at hrec
  rw [hrec, Nat.mul_assoc, ← Nat.pow_add, show a + (j.val+1) = m+1 by omega]
private theorem IndependentOrder.relabel {V : Type*} {n : ℕ}
    (e : Fin n ≃ V) (G : SimpleGraph V) (r : ℕ) :
    IndependentOrder.count (G.comap e) r = IndependentOrder.count G r := by
  classical
  apply Nat.card_congr
  refine e.finsetCongr.subtypeEquiv ?_
  intro S
  constructor
  · rintro ⟨hs,hi⟩
    refine ⟨by simpa using hs, ?_⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact hi u hu v hv
  · rintro ⟨hs,hi⟩
    refine ⟨by simpa using hs, ?_⟩
    intro u hu v hv
    exact hi _ (mem_map.mpr ⟨u,hu,rfl⟩) _ (mem_map.mpr ⟨v,hv,rfl⟩)

private abbrev IndependentOrder.AdjacencyTable (n : ℕ) :=
  {a : Fin n → Fin n → Bool // (∀ u v, a u v = a v u) ∧ (∀ u, ¬ a u u)}

private def IndependentOrder.independentSets {n : ℕ}
    (a : IndependentOrder.AdjacencyTable n) (r : ℕ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard r).filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ a.val u v)

private theorem IndependentOrder.count_table {n : ℕ}
    (a : IndependentOrder.AdjacencyTable n) (r : ℕ) :
    (IndependentOrder.independentSets a r).card = IndependentOrder.count (SimpleGraph.mk' a) r := by
  classical
  have hmem (S : Finset (Fin n)) : S ∈ IndependentOrder.independentSets a r ↔
      S.card = r ∧ IndependentOrder.independent (SimpleGraph.mk' a) S := by
    simp [IndependentOrder.independentSets, IndependentOrder.independent, SimpleGraph.mk',
      mem_powersetCard]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun S => ⟨S, (hmem _).mp S.property⟩
      invFun := fun S => ⟨S, (hmem _).mpr S.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem IndependentOrder.mk'_surjective (n : ℕ) :
    Function.Surjective (SimpleGraph.mk' (V := Fin n)) := by
  classical
  intro G
  let a (u v : Fin n) := decide (G.Adj u v)
  refine ⟨⟨a, ?_, ?_⟩, ?_⟩
  · intro u v
    simp only [a]
    exact congrArg (fun p => decide p) (propext ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩)
  · intro u
    simp [a]
  · ext u v
    simp [a, SimpleGraph.mk']

private abbrev IndependentOrder.Edge (n : ℕ) :=
  {p : Fin n × Fin n // p.1 < p.2}

private def IndependentOrder.tableOf {n : ℕ} (f : IndependentOrder.Edge n → Bool) :
    IndependentOrder.AdjacencyTable n := by
  let a (u v : Fin n) : Bool :=
    if h : u < v then f ⟨(u,v),h⟩ else if h : v < u then f ⟨(v,u),h⟩ else false
  refine ⟨a, ?_, ?_⟩
  · intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [a,h,not_lt_of_ge h.le]
    · subst v
      rfl
    · simp [a,h,not_lt_of_ge h.le]
  · intro u
    simp [a]

private theorem IndependentOrder.tableOf_surjective (n : ℕ) :
    Function.Surjective (IndependentOrder.tableOf (n := n)) := by
  intro a
  let f (p : IndependentOrder.Edge n) := a.val p.val.1 p.val.2
  refine ⟨f, Subtype.ext (funext fun u => funext fun v => ?_)⟩
  rcases lt_trichotomy u v with h | h | h
  · simp [IndependentOrder.tableOf,f,h]
  · subst v
    simp [IndependentOrder.tableOf, Bool.eq_false_iff.mpr (a.property.2 u)]
  · simp [IndependentOrder.tableOf,f,h,not_lt_of_ge h.le,a.property.1 v u]


private def IndependentOrder.realizes {m n b : ℕ} (rank : Fin (m+1) → Fin b)
    (G : SimpleGraph (Fin n)) : Prop :=
  (∃ S : Finset (Fin n), S.card = m+1 ∧ IndependentOrder.independent G S) ∧
  (∀ S : Finset (Fin n), IndependentOrder.independent G S → S.card ≤ m+1) ∧
  ∀ i j : Fin (m+1),
    IndependentOrder.count G (i.val+1) ≤ IndependentOrder.count G (j.val+1) ↔ rank i ≤ rank j

private theorem IndependentOrder.has_graph {m b : ℕ} (rank : Fin (m+1) → Fin b)
    (hb : b ≤ m+1) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IndependentOrder.realizes rank G := by
  classical
  let level (i : ℕ) := (rank ⟨m-i, by omega⟩).val + 1
  have hlevel (i : ℕ) (_ : i ≤ m) : 1 ≤ level i ∧ level i ≤ m+1 := by
    have hx := (rank ⟨m-i, by omega⟩).isLt
    dsimp [level]
    omega
  let t := IndependentOrder.width m
  let c := IndependentOrder.weakCopies m level
  let V := IndependentOrder.Vertex c t
  let G := IndependentOrder.graph c t
  let n := Nat.card V
  let e : Fin n ≃ V := (Finite.equivFinOfCardEq (rfl : Nat.card V = n)).symm
  let H := G.comap e
  have ht : 0 < t := by simp [t, IndependentOrder.width]
  have hc : 0 < c (Fin.last m) := by
    change 0 < IndependentOrder.layer m level (m - m)
    rw [Nat.sub_self, IndependentOrder.layer_eq]
    have hh := (hlevel 0 (by omega)).1
    simpa using (show 0 < level 0 by omega)
  let b₀ : IndependentOrder.Block c := ⟨Fin.last m,⟨0,hc⟩⟩
  let emb : Fin (m+1) ↪ V := ⟨fun v => ⟨b₀,v,⟨0,ht⟩⟩, by
    intro u v huv
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj huv).2)⟩
  have hfull : IndependentOrder.independent G (univ.map emb) := by
    intro x hx y hy ha
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := mem_map.mp hy
    exact ha.2.elim (fun h => h rfl) (fun h => ha.1 (congrArg emb (Fin.ext h)))
  refine ⟨n,H,⟨(univ.map emb).map e.symm.toEmbedding, by simp, ?_⟩, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    simpa [H, SimpleGraph.comap] using hfull x hx y hy
  · intro S hS
    apply (IndependentOrder.graph_bound c t (S.map e.toEmbedding) ?_).trans' (by simp)
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact hS u hu v hv
  · intro i j
    rw [IndependentOrder.relabel, IndependentOrder.relabel]
    have hcount (k : Fin (m+1)) :
        IndependentOrder.count G (k.val+1) = ((rank k).val+1) * t^(m+1) := by
      rw [IndependentOrder.exact_count m level hlevel]
      have hk := k.isLt
      have hh : (⟨m-(m-k.val), by omega⟩ : Fin (m+1)) = k := Fin.ext (by dsimp; omega)
      change ((rank ⟨m-(m-k.val), _⟩).val+1) * t^(m+1) = _
      rw [hh]
    rw [hcount, hcount]
    exact (Nat.mul_le_mul_right_iff (Nat.pow_pos ht)).trans (by change (rank i).val + 1 ≤ (rank j).val + 1 ↔ (rank i).val ≤ (rank j).val; omega)

private def IndependentOrder.realizesTable {n m b : ℕ} (rank : Fin (m+1) → Fin b)
    (a : IndependentOrder.AdjacencyTable n) : Prop :=
  (IndependentOrder.independentSets a (m+1)).Nonempty ∧
  (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, ¬ a.val u v) → S.card ≤ m+1) ∧
  ∀ i j : Fin (m+1),
    (IndependentOrder.independentSets a (i.val+1)).card ≤
      (IndependentOrder.independentSets a (j.val+1)).card ↔ rank i ≤ rank j

private instance {n m b : ℕ} (rank : Fin (m+1) → Fin b) (a : IndependentOrder.AdjacencyTable n) :
    Decidable (IndependentOrder.realizesTable rank a) := by
  unfold IndependentOrder.realizesTable
  infer_instance

private theorem IndependentOrder.realizes_table {n m b : ℕ} (rank : Fin (m+1) → Fin b)
    (a : IndependentOrder.AdjacencyTable n) :
    IndependentOrder.realizesTable rank a ↔ IndependentOrder.realizes rank (SimpleGraph.mk' a) := by
  unfold IndependentOrder.realizesTable IndependentOrder.realizes
  simp only [IndependentOrder.count_table]
  have hn : (IndependentOrder.independentSets a (m+1)).Nonempty ↔
      ∃ S : Finset (Fin n), S.card = m+1 ∧ IndependentOrder.independent (SimpleGraph.mk' a) S := by
    simp [Finset.Nonempty, IndependentOrder.independentSets, IndependentOrder.independent,
      SimpleGraph.mk', mem_powersetCard]
  rw [hn]
  rfl

private theorem IndependentOrder.has_table {m b : ℕ} (rank : Fin (m+1) → Fin b)
    (hb : b ≤ m+1) :
    ∃ n, ∃ f : IndependentOrder.Edge n → Bool,
      IndependentOrder.realizesTable rank (IndependentOrder.tableOf f) := by
  obtain ⟨n,G,hG⟩ := IndependentOrder.has_graph rank hb
  obtain ⟨a,rfl⟩ := IndependentOrder.mk'_surjective n G
  obtain ⟨f,rfl⟩ := IndependentOrder.tableOf_surjective n a
  exact ⟨n,f,(IndependentOrder.realizes_table rank _).mpr hG⟩

private abbrev IndependentOrder.Ranking (m : ℕ) :=
  Σ b : Fin (m+2), {rank : Fin (m+1) → Fin b.val // Function.Surjective rank}

private def IndependentOrder.minimum {m : ℕ} (r : IndependentOrder.Ranking m) : ℕ :=
  Nat.find (IndependentOrder.has_table r.2.val (by have := r.1.isLt; omega))

private theorem IndependentOrder.exactMinimum {m : ℕ} (r : IndependentOrder.Ranking m) :
    (∃ G : SimpleGraph (Fin (IndependentOrder.minimum r)), IndependentOrder.realizes r.2.val G) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IndependentOrder.realizes r.2.val G →
      IndependentOrder.minimum r ≤ n := by
  have hb : r.1.val ≤ m+1 := by have := r.1.isLt; omega
  obtain ⟨f,hf⟩ := Nat.find_spec (IndependentOrder.has_table r.2.val hb)
  refine ⟨⟨SimpleGraph.mk' (IndependentOrder.tableOf f),
    (IndependentOrder.realizes_table r.2.val _).mp hf⟩, ?_⟩
  intro n G hG
  obtain ⟨a,rfl⟩ := IndependentOrder.mk'_surjective n G
  obtain ⟨f,rfl⟩ := IndependentOrder.tableOf_surjective n a
  exact Nat.find_min' (IndependentOrder.has_table r.2.val hb)
    ⟨f,(IndependentOrder.realizes_table r.2.val _).mpr hG⟩

private def IndependentOrder.orders (m : ℕ) : Finset ℕ :=
  (univ : Finset (IndependentOrder.Ranking m)).image IndependentOrder.minimum

private theorem IndependentOrder.orders_nonempty (m : ℕ) :
    (IndependentOrder.orders m).Nonempty := by
  let r : IndependentOrder.Ranking m := ⟨⟨m+1, by omega⟩, ⟨id, Function.surjective_id⟩⟩
  exact ⟨_, mem_image.mpr ⟨r, mem_univ r, rfl⟩⟩

private def IndependentOrder.uniformMinimum : ℕ → ℕ
  | 0 => 0
  | m+1 => (IndependentOrder.orders m).max' (IndependentOrder.orders_nonempty m)

private theorem IndependentOrder.count_eq_filter {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) :
    IndependentOrder.count G k = (by
      classical
      exact ((univ.powersetCard k).filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)).card : ℕ) := by
  classical
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun S => ⟨S, by
        have h := S.property
        simpa only [mem_filter, mem_powersetCard, subset_univ, true_and,
          IndependentOrder.independent] using h⟩
      invFun := fun S => ⟨S, by
        have h := S.property
        simpa only [mem_filter, mem_powersetCard, subset_univ, true_and,
          IndependentOrder.independent] using h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem IndependentOrder.realizes_iff {m n b : ℕ}
    (rank : Fin (m+1) → Fin b) (G : SimpleGraph (Fin n)) :
    IndependentOrder.realizes rank G ↔
      (0 < IndependentOrder.count G (m+1) ∧
        (∀ k, m+1 < k → IndependentOrder.count G k = 0) ∧
        ∀ i j : Fin (m+1),
          IndependentOrder.count G (i.val+1) ≤ IndependentOrder.count G (j.val+1) ↔ rank i ≤ rank j) := by
  have hpos (k : ℕ) : 0 < IndependentOrder.count G k ↔
      ∃ S : Finset (Fin n), S.card = k ∧ IndependentOrder.independent G S := by
    rw [IndependentOrder.count_eq_filter, card_pos]
    classical
    simp [Finset.Nonempty, mem_powersetCard, IndependentOrder.independent]
  unfold IndependentOrder.realizes
  rw [hpos]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨h₁, ?_, h₃⟩
    intro k hk
    by_contra! hne
    obtain ⟨S,hcard,hS⟩ := (hpos k).mp (Nat.pos_of_ne_zero hne)
    have := h₂ S hS
    omega
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨h₁, ?_, h₃⟩
    intro S hS
    by_contra! hcard
    have hp := (hpos S.card).mpr ⟨S,rfl,hS⟩
    rw [h₂ S.card hcard] at hp
    omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨IndependentOrder.uniformMinimum, ?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ k =>
    let orders := IndependentOrder.orders k
    let horder := IndependentOrder.orders_nonempty k
    let M := orders.max' horder
    have hM : M ∈ orders := max'_mem orders horder
    obtain ⟨witness, _, hwitness⟩ := mem_image.mp hM
    constructor
    · intro b rank hsurj
      have hb : b ≤ k+1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective rank hsurj
      let r : IndependentOrder.Ranking k := ⟨⟨b,by omega⟩, ⟨rank,hsurj⟩⟩
      let n := IndependentOrder.minimum r
      have hn : n ∈ orders := mem_image.mpr ⟨r,mem_univ _,rfl⟩
      obtain ⟨G,hG⟩ := (IndependentOrder.exactMinimum r).1
      refine ⟨n, G, le_max' orders n hn, ?_⟩
      have hh := (IndependentOrder.realizes_iff rank G).mp hG
      simpa only [IndependentOrder.count_eq_filter] using hh
    · refine ⟨witness.1.val, witness.2.val, witness.2.property, ?_⟩
      intro n G hG
      have hh := (IndependentOrder.realizes_iff witness.2.val G).mpr (by
        simpa only [IndependentOrder.count_eq_filter] using hG)
      change M ≤ n
      rw [← hwitness]
      exact (IndependentOrder.exactMinimum witness).2 n G hh
