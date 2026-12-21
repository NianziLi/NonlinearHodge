import NonlinearBKNMorphism.Geometry.Energy.SmoothAdjointCalculus

/-! The fixed-curve Dolbeault complex in the principal operator
coordinate β, as used in Li–Sheng near line 2749. -/

noncomputable section

open Complex LieAlgebra Filter Set
open scoped Topology ContDiff Classical

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}

/-- The reference Higgs field is a smooth holomorphic section of
ad P ⊗ K. Stability is unnecessary for this calculation with a marked
special fiber, so the data include all stable pairs. -/
structure FixedPair (P : Principal C j Y) where
  phi : Table ι L
  form : GlobalForm P id phi
  hol : ∀ x i, x ∈ (j.e i).source → ∀ l : L →ₗ[ℂ] ℂ,
    DifferentiableAt ℂ (fun w => l (phi i w)) (j.e i x)

variable {H : FixedPair P}

abbrev Coeff (ι L : Type*) := Table ι L × Table ι L

def rightTest (l : L →ₗ[ℂ] ℂ) (v : L) : L →ₗ[ℂ] ℂ where
  toFun := fun x => l ⁅x, v⁆
  map_add' := by
    intro x y
    change l ⁅x + y, v⁆ = l ⁅x, v⁆ + l ⁅y, v⁆
    rw [add_lie, map_add]
  map_smul' := by
    intro c x
    change l ⁅c • x, v⁆ = c • l ⁅x, v⁆
    rw [smul_lie, map_smul]

theorem flip_lie (x y : L) : -⁅x, y⁆ = ⁅y, x⁆ := by
  have e := lie_self (x + y)
  rw [add_lie, lie_add, lie_add, lie_self, lie_self, zero_add, add_zero] at e
  calc
    -⁅x, y⁆ = -⁅x, y⁆ + (⁅x, y⁆ + ⁅y, x⁆) := by rw [e, add_zero]
    _ = _ := by abel

structure ClosedAt (H : FixedPair P) (v : Coeff ι L) (x : X) : Prop where
  beta : FormAt P star v.1 x
  psi : FormAt P id v.2 x
  closed : ∀ i, x ∈ (j.e i).source →
    DbarAt (v.2 i) (j.e i x) (-⁅v.1 i (j.e i x), H.phi i (j.e i x)⁆)

/-- Global elements of the kernel of the degree-one differential. -/
structure Cycle (H : FixedPair P) where
  val : Coeff ι L
  offB : Off j val.1
  offF : Off j val.2
  good : ∀ x, ClosedAt H val x

theorem cycle_ext {v w : Cycle H} (e : v.val = w.val) : v = w := by
  cases v with
  | mk a b c d =>
    cases w with
    | mk f g k m =>
      change a = f at e
      subst f
      rfl

theorem ClosedAt.add {v w : Coeff ι L} {x : X}
    (hv : ClosedAt H v x) (hw : ClosedAt H w x) : ClosedAt H (v + w) x := by
  refine ⟨hv.beta.add hw.beta, hv.psi.add hw.psi, ?_⟩
  intro i hi
  let z := j.e i x
  have h : -⁅v.1 i z + w.1 i z, H.phi i z⁆ =
      -⁅v.1 i z, H.phi i z⁆ + -⁅w.1 i z, H.phi i z⁆ := by
    rw [add_lie]
    abel
  change DbarAt (fun t => v.2 i t + w.2 i t) z (-⁅v.1 i z + w.1 i z, H.phi i z⁆)
  rw [h]
  exact bar_add (hv.closed i hi) (hw.closed i hi)

theorem ClosedAt.congr {v w : Coeff ι L} {x : X}
    (hv : ClosedAt H v x) (hb : SameNear j x w.1 v.1) (hf : SameNear j x w.2 v.2) :
    ClosedAt H w x := by
  refine ⟨hv.beta.congr hb, hv.psi.congr hf, ?_⟩
  intro i hi
  rw [hb.values i hi]
  exact bar_congr (hv.closed i hi) (hf i hi)

/-- The degree-zero differential in a reference holomorphic frame. -/
def boundary (H : FixedPair P) (u : Table ι L) : Coeff ι L :=
  (dZero P u, fun i z => ⁅H.phi i z, u i z⁆)

/-- The product rule proves that the image of the degree-zero
differential is in the kernel. This is local on the base. -/
theorem boundary_closed (H : FixedPair P) {u : Table ι L} {U : Set X}
    (hU : IsOpen U) (hu : ∀ x ∈ U, FormAt P weightZero u x) (x : X) (hx : x ∈ U) :
    ClosedAt H (boundary H u) x := by
  refine ⟨dZero_form hU hu x hx, ?_, ?_⟩
  · constructor
    · intro i hi l
      exact smooth_action C.B (fun w => ad ℂ L (H.phi i w)) (u i) (j.e i x)
        (fun v m => (H.form.regular x).smooth i hi (rightTest m v))
        ((hu x hx).smooth i hi) l
    · intro i k hi hk
      change ⁅H.phi i (j.e i x), u i (j.e i x)⁆ =
        j.jac i k x • P.adjoint.g i k x ⁅H.phi k (j.e k x), u k (j.e k x)⁆
      have h := (hu x hx).glue i k hi hk
      simp only [weightZero, one_smul] at h
      rw [(H.form.regular x).glue i k hi hk, h]
      simp only [id_eq, smul_lie, P.adjoint.bracket i k x hi hk]
  · intro i hi
    change DbarAt (fun w => ⁅H.phi i w, u i w⁆) (j.e i x)
      (-⁅dZero P u i (j.e i x), H.phi i (j.e i x)⁆)
    rw [flip_lie]
    exact hol_action C.B (fun w => ad ℂ L (H.phi i w)) (u i) (j.e i x)
      (dZero P u i (j.e i x)) (fun v l => H.hol x i hi (rightTest l v))
      (dZero_spec (hu x hx) i hi)

/-- Difference of representatives equal to the infinitesimal variation
of u, expressed by a derivative test before choosing any basis. -/
def Move (H : FixedPair P) (v w : Coeff ι L) (u : Table ι L) (x : X) : Prop :=
  ∀ i, x ∈ (j.e i).source →
    DbarAt (u i) (j.e i x) (w.1 i (j.e i x) - v.1 i (j.e i x)) ∧
    w.2 i (j.e i x) - v.2 i (j.e i x) = ⁅H.phi i (j.e i x), u i (j.e i x)⁆

namespace Move

variable {v w q : Coeff ι L} {u t : Table ι L} {x : X}

theorem zero (H : FixedPair P) (v : Coeff ι L) (x : X) : Move H v v 0 x := by
  intro i hi
  constructor
  · rw [sub_self]
    exact bar_zero _
  · simp only [Pi.zero_apply, sub_self, lie_zero]

theorem add (h : Move H v w u x) (k : Move H w q t x) : Move H v q (u + t) x := by
  intro i hi
  obtain ⟨bu, pu⟩ := h i hi
  obtain ⟨bt, pt⟩ := k i hi
  let z := j.e i x
  constructor
  · have e : q.1 i z - v.1 i z = (w.1 i z - v.1 i z) + (q.1 i z - w.1 i z) := by abel
    rw [e]
    exact bar_add bu bt
  · simp only [Pi.add_apply, lie_add]
    rw [← pu, ← pt]
    abel

theorem neg (h : Move H v w u x) : Move H w v (-u) x := by
  intro i hi
  obtain ⟨b, p⟩ := h i hi
  constructor
  · rw [← neg_sub]
    exact bar_neg b
  · simp only [Pi.neg_apply, lie_neg]
    rw [← p, neg_sub]

theorem parameter (h : Move H v w u x) (e : SameNear j x t u) : Move H v w t x := by
  intro i hi
  refine ⟨bar_congr (h i hi).1 (e i hi), ?_⟩
  rw [e.values i hi]
  exact (h i hi).2

theorem target (h : Move H v w u x) (eb : SameAt j x q.1 w.1)
    (ef : SameAt j x q.2 w.2) : Move H v q u x := by
  intro i hi
  rw [eb i hi, ef i hi]
  exact h i hi

theorem unique (h : Move H v w u x) (k : Move H v q u x) :
    SameAt j x w.1 q.1 ∧ SameAt j x w.2 q.2 := by
  constructor
  · intro i hi
    have e := bar_unique (h i hi).1 (k i hi).1
    simpa only [sub_add_cancel] using
      congrArg (fun y : L => y + v.1 i (j.e i x)) e
  · intro i hi
    have e := (h i hi).2.trans (k i hi).2.symm
    simpa only [sub_add_cancel] using
      congrArg (fun y : L => y + v.2 i (j.e i x)) e

theorem boundary_move (H : FixedPair P) (v : Coeff ι L)
    (hu : FormAt P weightZero u x) : Move H v (v + boundary H u) u x := by
  intro i hi
  let z := j.e i x
  change DbarAt (u i) z ((v.1 i z + dZero P u i z) - v.1 i z) ∧
    (v.2 i z + ⁅H.phi i z, u i z⁆) - v.2 i z = ⁅H.phi i z, u i z⁆
  rw [add_sub_cancel_left, add_sub_cancel_left]
  exact ⟨dZero_spec hu i hi, rfl⟩

end Move

def translate (v : Cycle H) (u : ZeroForm P) : Cycle H where
  val := v.val + boundary H u.val
  offB := by
    intro i z hz
    change v.val.1 i z + dZero P u.val i z = 0
    simp only [v.offB i z hz, dZero, if_neg hz, zero_add]
  offF := by
    intro i z hz
    change v.val.2 i z + ⁅H.phi i z, u.val i z⁆ = 0
    rw [v.offF i z hz, H.form.off i z hz, zero_lie, zero_add]
  good := fun x => (v.good x).add
    (boundary_closed H isOpen_univ (fun y _ => u.property.regular y) x (mem_univ x))

theorem translate_move (v : Cycle H) (u : ZeroForm P) (x : X) :
    Move H v.val (translate v u).val u.val x :=
  Move.boundary_move H v.val (u.property.regular x)

theorem move_unique {v w q : Cycle H} {u : Table ι L}
    (h : ∀ x, Move H v.val w.val u x) (k : ∀ x, Move H v.val q.val u x) : w = q := by
  apply cycle_ext
  apply Prod.ext
  · exact tables_equal w.offB q.offB (fun x => ((h x).unique (k x)).1)
  · exact tables_equal w.offF q.offF (fun x => ((h x).unique (k x)).2)

/-- The quotient relation is exactly difference by the image of
u ↦ (∂̄_J u, [Φ,u]). -/
def Homologous (v w : Cycle H) : Prop :=
  ∃ u : ZeroForm P, ∀ x, Move H v.val w.val u.val x

theorem homologous_iff (v w : Cycle H) :
    Homologous v w ↔ ∃ u : ZeroForm P, w.val = v.val + boundary H u.val := by
  constructor
  · rintro ⟨u, hu⟩
    have e := move_unique (v := v) (w := w) (q := translate v u) hu (translate_move v u)
    exact ⟨u, congrArg Cycle.val e⟩
  · rintro ⟨u, e⟩
    refine ⟨u, ?_⟩
    intro x
    rw [e]
    exact translate_move v u x

def dolbeaultSetoid (H : FixedPair P) : Setoid (Cycle H) where
  r := Homologous
  iseqv := by
    constructor
    · intro v
      exact ⟨⟨0, GlobalForm.zero P weightZero⟩, Move.zero H v.val⟩
    · intro v w h
      obtain ⟨u, hu⟩ := h
      exact ⟨⟨-u.val, u.property.neg⟩, fun x => (hu x).neg⟩
    · intro v w q h k
      obtain ⟨u, hu⟩ := h
      obtain ⟨t, ht⟩ := k
      exact ⟨⟨u.val + t.val, u.property.add t.property⟩, fun x => (hu x).add (ht x)⟩

/-- Conversion to the 1/(2i) normalization of the configuration-space
coordinate. The principal Dolbeault velocity itself has coefficient one. -/
theorem normalized_closed (v : Cycle H) (x : X) (i : ι)
    (hi : x ∈ (j.e i).source) :
    DbarAt (v.val.2 i) (j.e i x)
      (-((1 / ((2 : ℂ) * I)) •
        ⁅((2 : ℂ) * I) • v.val.1 i (j.e i x), H.phi i (j.e i x)⁆)) := by
  have hn : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  rw [smul_lie, smul_smul, div_mul_cancel₀ _ hn, one_smul]
  exact (v.good x).closed i hi

end ComplexFiberBundle.Geometry.Energy.HiggsJets

end
