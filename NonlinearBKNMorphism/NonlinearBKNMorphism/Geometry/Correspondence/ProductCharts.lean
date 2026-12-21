import NonlinearBKNMorphism.Geometry.Correspondence.BalancedCoherent
import NonlinearBKNMorphism.Geometry.Correspondence.GraphDensity

/-!
# Constructing the horizontal and vertical blocks of a balanced tensor

Fix a base trivialization. On changing the fiber chart the total
coordinate change has differential the product of the identity and
the fiber differential. Consequently the quotient of the fiber and
total Jacobians has the same value in every fiber chart. Contract the
source bivector against each base coordinate covector and use this
quotient to obtain a function and a tangent field on the fixed fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open Coupling Graphs.GraphVolume Graphs.Hamiltonian MeasureTheory Filter
open scoped Manifold Topology

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}


namespace Balanced
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace E M]
    {α : Measure M} {β : Measure E} {U : VolumeAtlas α β} (h : Balanced U n)

/-- Coordinates in every chart come from the same source vectors. -/
def FrameChange : Prop :=
  ∀ p q x hp hq r,
    U.baseChange p q x hp hq (h.v p x r) = h.v q x r ∧
    U.baseChange p q x hp hq (h.w p x r) = h.w q x r

theorem frameChange_of_global (v w : M → Fin n → E)
    (hv : ∀ i x, x ∈ (U.patch i).chart.source → ∀ r,
      Global.D E E (U.patch i).chart.symm ((U.patch i).chart x) (h.v i x r) = v x r)
    (hw : ∀ i x, x ∈ (U.patch i).chart.source → ∀ r,
      Global.D E E (U.patch i).chart.symm ((U.patch i).chart x) (h.w i x r) = w x r) :
    h.FrameChange := by
  intro p q x hp hq r
  constructor
  · have ht : (U.tangentCoords p x hp).symm (h.v p x r) =
        (U.tangentCoords q x hq).symm (h.v q x r) :=
      (hv p x hp r).trans (hv q x hq r).symm
    exact (congrArg (U.tangentCoords q x hq) ht).trans
      ((U.tangentCoords q x hq).apply_symm_apply _)
  · have ht : (U.tangentCoords p x hp).symm (h.w p x r) =
        (U.tangentCoords q x hq).symm (h.w q x r) :=
      (hw p x hp r).trans (hw q x hq r).symm
    exact (congrArg (U.tangentCoords q x hq) ht).trans
      ((U.tangentCoords q x hq).apply_symm_apply _)

theorem frameChange_of_frameCharts [NormedSpace ℂ E]
    {fr : M → Module.Basis (Fin n) ℂ E} (fc : FrameCharts h fr) :
    h.FrameChange :=
  h.frameChange_of_global (fun x r => fr x r) (fun x r => Complex.I • fr x r)
    fc.first fc.second

/-- Contract the second leg of the inverse bivector. -/
def contraction (p : Fin U.count) (x : M) (c : E →ₗ[ℝ] ℝ) : E :=
  ∑ r, (c (h.w p x r) • h.v p x r - c (h.v p x r) • h.w p x r)

theorem contraction_coord [FiniteDimensional ℝ E] (p : Fin U.count)
    (x : M) (hx : x ∈ (U.patch p).chart.source) (j l : Fin U.dim) :
    U.basis.coord j (h.contraction p x (U.basis.coord l)) =
      (U.patch p).jac x * h.D p j l ((U.patch p).chart x) := by
  let c := (U.basis.coord j).toContinuousLinearMap
  let d := (U.basis.coord l).toContinuousLinearMap
  have he := h.inverse p x hx (c.smulRight d)
  change (U.patch p).jac x * (∑ a, ∑ b, h.D p a b ((U.patch p).chart x) *
      (c (U.basis a) * d (U.basis b))) =
      ∑ r, (c (h.v p x r) * d (h.w p x r) - c (h.w p x r) * d (h.v p x r)) at he
  have ht : (∑ a, ∑ b, h.D p a b ((U.patch p).chart x) *
      (c (U.basis a) * d (U.basis b))) = h.D p j l ((U.patch p).chart x) := by
    simp [c,d,Module.Basis.coord_apply,Finsupp.single_apply]
  rw [ht] at he
  rw [he]
  simp only [contraction, map_sum, map_sub, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ => congrArg₂ (· - ·) (mul_comm _ _) (mul_comm _ _)

theorem contraction_change (frame : h.FrameChange) (p q : Fin U.count) (x : M)
    (hp : x ∈ (U.patch p).chart.source) (hq : x ∈ (U.patch q).chart.source)
    (c : E →ₗ[ℝ] ℝ) (hc : ∀ u, c (U.baseChange p q x hp hq u) = c u) :
    U.baseChange p q x hp hq (h.contraction p x c) = h.contraction q x c := by
  simp only [contraction, map_sum, map_sub, map_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← (frame p q x hp hq r).1, ← (frame p q x hp hq r).2, hc, hc]

end Balanced

/-- The adapted product data contain no coefficient functions or
tangent fields on the fiber. -/
structure ProductCharts (T : VolumeAtlas μ ν) (A : VolumeAtlas σ τ) (C : VolumeAtlas δ dV)
    (π : X → S) where
  patch : Fin A.count → Fin C.count → Fin T.count
  index : (Fin A.dim ⊕ Fin C.dim) ≃ Fin T.dim
  base : ∀ j, T.basis (index (.inl j)) = (A.basis j,0)
  vertical : ∀ r, T.basis (index (.inr r)) = (0,C.basis r)
  fiber : ∀ i b, b ∈ (A.patch i).chart.target →
    F ≃ {x // π x = (A.patch i).chart.symm b}
  inside : ∀ i b hb a y, y ∈ (C.patch a).chart.source →
    (fiber i b hb y).val ∈ (T.patch (patch i a)).chart.source
  product : ∀ i b hb a y, y ∈ (C.patch a).chart.source →
    (T.patch (patch i a)).chart (fiber i b hb y).val = (b,(C.patch a).chart y)

namespace ProductCharts
variable (P : ProductCharts T A C π)

theorem in_product (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (a : Fin C.count) (z : V) (hz : z ∈ (C.patch a).chart.target) :
    (b,z) ∈ (T.patch (P.patch i a)).chart.target := by
  have hy := (C.patch a).chart.map_target hz
  have h := (T.patch (P.patch i a)).chart.map_source (P.inside i b hb a _ hy)
  rw [P.product i b hb a _ hy, (C.patch a).chart.right_inv hz] at h
  exact h

theorem inverse_product (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (a : Fin C.count) (z : V) (hz : z ∈ (C.patch a).chart.target) :
    (T.patch (P.patch i a)).chart.symm (b,z) =
      (P.fiber i b hb ((C.patch a).chart.symm z)).val := by
  have hy := (C.patch a).chart.map_target hz
  have h := (T.patch (P.patch i a)).chart.left_inv (P.inside i b hb a _ hy)
  rwa [P.product i b hb a _ hy, (C.patch a).chart.right_inv hz] at h

/-- Over a fixed base chart the change of fiber chart acts by a
product on an open neighborhood in the total-space coordinates. -/
theorem fiber_germ (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : y ∈ (C.patch d).chart.source) :
    let p := (T.patch (P.patch i a)).chart
    let q := (T.patch (P.patch i d)).chart
    let c := (C.patch a).chart
    let e := (C.patch d).chart
    q ∘ p.symm =ᶠ[𝓝 (b,c y)] fun z => (z.1,(e ∘ c.symm) z.2) := by
  intro p q c e
  have hy : c y ∈ (c.symm.trans e).source := ⟨c.map_source ha, by
    change c.symm (c y) ∈ e.source
    rwa [c.left_inv ha]⟩
  filter_upwards [((A.patch i).chart.open_target.prod (c.symm.trans e).open_source).mem_nhds
    (show (b,c y) ∈ (A.patch i).chart.target ×ˢ (c.symm.trans e).source from ⟨hb,hy⟩)]
    with z hz
  change (T.patch (P.patch i d)).chart ((T.patch (P.patch i a)).chart.symm (z.1,z.2)) =
    (z.1,(C.patch d).chart ((C.patch a).chart.symm z.2))
  rw [P.inverse_product i z.1 hz.1 a z.2 hz.2.1]
  exact P.product i z.1 hz.1 d _ hz.2.2

theorem fiber_change (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : y ∈ (C.patch d).chart.source) (u : B × V) :
    T.baseChange (P.patch i a) (P.patch i d) (P.fiber i b hb y).val
      (P.inside i b hb a y ha) (P.inside i b hb d y hd) u =
        (u.1, C.baseChange a d y ha hd u.2) := by
  let c := (C.patch a).chart
  let e := (C.patch d).chart
  have h : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e (c.symm (c y)) := by
    rw [c.left_inv ha]
    exact C.chart_diff d y hd
  have h' := mdifferentiableAt_iff_differentiableAt.mp
    (h.comp (c y) (C.inverse_diff a _ (c.map_source ha)))
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (b,c y))
  have h₂ := h'.hasFDerivAt.comp (b,c y) (hasFDerivAt_snd (𝕜 := ℝ))
  have h₃ := (h₁.prodMk h₂).congr_of_eventuallyEq (P.fiber_germ i b hb a d y ha hd)
  change (T.baseChange (P.patch i a) (P.patch i d) (P.fiber i b hb y).val
      (P.inside i b hb a y ha) (P.inside i b hb d y hd)).toContinuousLinearMap u =
      (u.1,(C.baseChange a d y ha hd).toContinuousLinearMap u.2)
  rw [T.baseChange_eq, P.product i b hb a y ha, h₃.fderiv, C.baseChange_eq]
  rfl

theorem coord_fst (j : Fin A.dim) (u : B × V) :
    T.basis.coord (P.index (.inl j)) u = A.basis.coord j u.1 := by
  have eq : T.basis.coord (P.index (.inl j)) =
      (A.basis.coord j).comp (LinearMap.fst ℝ B V) := by
    apply T.basis.ext
    intro r
    obtain ⟨k,rfl⟩ := P.index.surjective r
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self]
    cases k <;> simp [Finsupp.single_apply, P.base, P.vertical]
  rw [eq]
  rfl

theorem coord_snd (r : Fin C.dim) (u : B × V) :
    T.basis.coord (P.index (.inr r)) u = C.basis.coord r u.2 := by
  have eq : T.basis.coord (P.index (.inr r)) =
      (C.basis.coord r).comp (LinearMap.snd ℝ B V) := by
    apply T.basis.ext
    intro j
    obtain ⟨k,rfl⟩ := P.index.surjective j
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self]
    cases k <;> simp [Finsupp.single_apply, P.base, P.vertical]
  rw [eq]
  rfl

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

theorem fiber_det (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : y ∈ (C.patch d).chart.source) :
    T.baseAbsDet (T.baseChange (P.patch i a) (P.patch i d) (P.fiber i b hb y).val
      (P.inside i b hb a y ha) (P.inside i b hb d y hd)) =
      C.baseAbsDet (C.baseChange a d y ha hd) := by
  let t := T.baseChange (P.patch i a) (P.patch i d) (P.fiber i b hb y).val
    (P.inside i b hb a y ha) (P.inside i b hb d y hd)
  let e := C.baseChange a d y ha hd
  have ht (u : B × V) : t u = (u.1,e u.2) := P.fiber_change i b hb a d y ha hd u
  have h := block_det t.toContinuousLinearMap (ContinuousLinearMap.id ℝ B)
    (fun u => by change (t u).1 = u.1; rw [ht])
  have hh : fiberBlock t.toContinuousLinearMap = e.toLinearEquiv.toLinearMap := by
    ext v
    change (t (0,v)).2 = e v
    rw [ht]
  rw [hh, show (ContinuousLinearMap.id ℝ B).det = 1 from LinearMap.det_id, one_mul] at h
  rw [VolumeAtlas.baseAbsDet, PositiveBivector.change, LinearMap.det_toMatrix,
    VolumeAtlas.baseAbsDet, PositiveBivector.change, LinearMap.det_toMatrix]
  exact congrArg abs h

/-- The scaled contraction in a single fiber chart. -/
def localField (g : Balanced T n) (i : Fin A.count) (l : Fin A.dim)
    (b : B) (hb : b ∈ (A.patch i).chart.target) (a : Fin C.count)
    (y : F) (ha : y ∈ (C.patch a).chart.source) : B × V :=
  let x := (P.fiber i b hb y).val
  let z := g.contraction (P.patch i a) x (T.basis.coord (P.index (.inl l)))
  ((C.patch a).jac y / (T.patch (P.patch i a)).jac x) •
    (z.1, (C.tangentCoords a y ha).symm z.2)

variable (g : Balanced T n) (frame : g.FrameChange) (tj : T.JacobianLaw) (cj : C.JacobianLaw)

include frame tj cj in
theorem localField_eq (i : Fin A.count) (l : Fin A.dim)
    (b : B) (hb : b ∈ (A.patch i).chart.target) (a d : Fin C.count)
    (y : F) (ha : y ∈ (C.patch a).chart.source) (hd : y ∈ (C.patch d).chart.source) :
    P.localField g i l b hb a y ha = P.localField g i l b hb d y hd := by
  let x := (P.fiber i b hb y).val
  let p := P.patch i a
  let q := P.patch i d
  have hp := P.inside i b hb a y ha
  have hq := P.inside i b hb d y hd
  have ratio : (C.patch d).jac y / (T.patch q).jac x =
      (C.patch a).jac y / (T.patch p).jac x := by
    rw [T.jac_baseChange tj p q x hp hq, C.jac_baseChange cj a d y ha hd,
      P.fiber_det i b hb a d y ha hd, mul_div_mul_right _ _ (C.baseAbsDet_pos _).ne']
  let c := T.basis.coord (P.index (.inl l))
  have hc (u : B × V) : c (T.baseChange p q x hp hq u) = c u := by
    rw [P.fiber_change i b hb a d y ha hd, P.coord_fst, P.coord_fst]
  have he := g.contraction_change frame p q x hp hq c hc
  rw [P.fiber_change i b hb a d y ha hd] at he
  unfold localField
  dsimp only
  rw [ratio, ← he]
  simp only [VolumeAtlas.baseChange, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

open scoped Classical in
/-- The two horizontal-column blocks, in base coordinates and
intrinsic fiber tangent coordinates respectively. -/
def field (i : Fin A.count) (l : Fin A.dim) (b : B) (y : F) : B × V :=
  if hb : b ∈ (A.patch i).chart.target then
    P.localField g i l b hb (C.covers y).choose y (C.covers y).choose_spec else 0

include frame tj cj in
theorem field_eq (i : Fin A.count) (l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) (a : Fin C.count) (y : F)
    (ha : y ∈ (C.patch a).chart.source) :
    P.field g i l b y = P.localField g i l b hb a y ha := by
  rw [field, dite_eq_left hb]
  exact P.localField_eq g frame tj cj i l b hb _ a y (C.covers y).choose_spec ha

include frame tj cj in
theorem horizontal (i : Fin A.count) (j l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) (a : Fin C.count) (y : F)
    (ha : y ∈ (C.patch a).chart.source) :
    A.basis.coord j (P.field g i l b y).1 = (C.patch a).jac y *
      g.D (P.patch i a) (P.index (.inl j)) (P.index (.inl l)) (b,(C.patch a).chart y) := by
  have hp := P.inside i b hb a y ha
  have h := g.contraction_coord (P.patch i a) _ hp (P.index (.inl j)) (P.index (.inl l))
  rw [P.product i b hb a y ha, P.coord_fst] at h
  rw [P.field_eq g frame tj cj i l b hb a y ha]
  simp only [localField, Prod.smul_fst, map_smul, smul_eq_mul, h]
  rw [← mul_assoc, div_mul_cancel₀ _ ((T.patch _).positive _ hp).ne']

include frame tj cj in
theorem vertical_eval (i : Fin A.count) (l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) (a : Fin C.count) (r : Fin C.dim)
    (y : F) (ha : y ∈ (C.patch a).chart.source) :
    C.basis.coord r (C.tangentCoords a y ha (P.field g i l b y).2) =
      (C.patch a).jac y *
      g.D (P.patch i a) (P.index (.inr r)) (P.index (.inl l)) (b,(C.patch a).chart y) := by
  have hp := P.inside i b hb a y ha
  have h := g.contraction_coord (P.patch i a) _ hp (P.index (.inr r)) (P.index (.inl l))
  rw [P.product i b hb a y ha, P.coord_snd] at h
  rw [P.field_eq g frame tj cj i l b hb a y ha]
  let e : V ≃L[ℝ] V := C.tangentCoords a y ha
  let x := (P.fiber i b hb y).val
  let t := g.contraction (P.patch i a) x (T.basis.coord (P.index (.inl l)))
  change C.basis.coord r (e (((C.patch a).jac y / (T.patch (P.patch i a)).jac x) •
    e.symm t.2)) = _
  rw [map_smul, e.apply_symm_apply, map_smul, smul_eq_mul, h, ← mul_assoc,
    div_mul_cancel₀ _ ((T.patch _).positive _ hp).ne']

include frame tj cj in
theorem vertical_weighted (i : Fin A.count) (l : Fin A.dim) (b : B)
    (hb : b ∈ (A.patch i).chart.target) (a : Fin C.count) (r : Fin C.dim)
    (z : V) (hz : z ∈ (C.patch a).chart.target) :
    C.weighted (fun y => (P.field g i l b y).2) a r z =
      g.D (P.patch i a) (P.index (.inr r)) (P.index (.inl l)) (b,z) := by
  have hy := (C.patch a).chart.map_target hz
  have h := P.vertical_eval g frame tj cj i l b hb a r _ hy
  rw [(C.patch a).chart.right_inv hz] at h
  apply mul_left_cancel₀ ((C.patch a).positive _ hy).ne'
  exact (by
    change (C.patch a).jac ((C.patch a).chart.symm z) * (_ / (C.patch a).jac _) = _
    rw [mul_div_cancel₀ _ ((C.patch a).positive _ hy).ne']
    exact h)

/-- Both blocks of the density-weighted inverse are determined by the
product charts, the source frame and the two ordinary Jacobian laws. -/
def toFiberBlocks (g : Balanced T n) (frame : g.FrameChange)
    (tj : T.JacobianLaw) (cj : C.JacobianLaw) : FiberBlocks g A C π where
  patch := P.patch
  index := P.index
  base := P.base
  vertical := P.vertical
  fiber := P.fiber
  inside := P.inside
  product := P.product
  H i j l b y := A.basis.coord j (P.field g i l b y).1
  Z i l b y := (P.field g i l b y).2
  horizontal_block := P.horizontal g frame tj cj
  vertical_block := P.vertical_weighted g frame tj cj

end ProductCharts
end NonlinearBKNMorphism.Bochner
