import NonlinearBKNMorphism.Geometry.Coupling.AssociatedGlobal
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# Local actions in a smooth reduction frame

A change from smooth reduction coordinates to a holomorphic fiber
chart need not itself be holomorphic. The real lifts act by real
differentiation on the analytic coefficients. This identifies their
bracket on either side of a smooth coordinate change. Vertical fields
are compared on a single fiber, where the base point stays fixed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.ReductionFrames

open Filter Set VectorField Coupling Coupling.Associated
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open scoped Topology ContDiff Manifold
universe u


section Transfer

variable {U W R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup R] [NormedSpace ℝ R]

private theorem transfer {j : U → R} {f : U → W} {x : U} {X Y : U → U} {a b : W → R}
    (hj : ContDiffAt ℝ ∞ j x) (hf : DifferentiableAt ℝ f x)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x)
    (ha : DifferentiableAt ℝ a (f x)) (hb : DifferentiableAt ℝ b (f x))
    (u : (fun t => fderiv ℝ j t (X t)) =ᶠ[𝓝 x] a ∘ f)
    (v : (fun t => fderiv ℝ j t (Y t)) =ᶠ[𝓝 x] b ∘ f) :
    fderiv ℝ j x (lieBracket ℝ X Y x) =
      fderiv ℝ b (f x) (fderiv ℝ f x (X x)) - fderiv ℝ a (f x) (fderiv ℝ f x (Y x)) := by
  rw [fderiv_apply_lieBracket hj (by simp) hx hy, u.fderiv_eq, v.fderiv_eq,
    fderiv_comp x ha hf, fderiv_comp x hb hf]
  rfl

end Transfer

variable {B F : Type u} {L E ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
    [AddCommGroup E] [Module ℂ E]
    {c : FieldChart B F L E} {t : B × F} {A : B →ₗ[ℂ] L} {D : B →ₗ⋆[ℂ] L}

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem product_derivative {f : B × F → F}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℂ (fun z => f (t.1,z)) t.2)
    (a : B) (b : F) :
    fderiv ℝ f t (a,b) = fderiv ℝ (fun x => f (x,t.2)) t.1 a +
      fderiv ℂ (fun z => f (t.1,z)) t.2 b := by
  let l : B → B × F := fun x => (x,t.2)
  let r : F → B × F := fun z => (t.1,z)
  have hl : HasFDerivAt l (ContinuousLinearMap.inl ℝ B F) t.1 :=
    (hasFDerivAt_id t.1).prodMk (hasFDerivAt_const t.2 t.1)
  have hr : HasFDerivAt r (ContinuousLinearMap.inr ℝ B F) t.2 :=
    (hasFDerivAt_const t.1 t.2).prodMk (hasFDerivAt_id t.2)
  have eq : (a,b) = ContinuousLinearMap.inl ℝ B F a + ContinuousLinearMap.inr ℝ B F b := by
    simp
  rw [eq, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← (hf.hasFDerivAt.comp t.1 hl).fderiv, ← (hf.hasFDerivAt.comp t.2 hr).fderiv]
  have he : fderiv ℝ (f ∘ r) t.2 = _ := hg.fderiv_restrictScalars ℝ
  rw [he]
  rfl

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ F] in
private theorem delta_sum (f : B → F) (x a : B) :
    delta true f x a + delta false f x a = fderiv ℝ f x a := by
  simp only [delta, splitC, Bool.false_eq_true, ↓reduceIte, coeff10, coeff01, ← smul_add]
  rw [show ∀ x y : F, (x - y) + (x + y) = (2 : ℂ) • x from fun x y => by rw [two_smul]; abel,
    smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

/-- The sum of the two Wirtinger actions is real differentiation on
a test function smooth on the total chart and holomorphic on its fiber. -/
theorem apply_real (ht : t ∈ c.domain) (a : B)
    (ha : c.Lift true a (A a)) (hd : c.Lift false a (D a)) (f : E)
    (h₁ : DifferentiableAt ℝ (c.value f) t)
    (h₂ : DifferentiableAt ℂ (fun z => c.value f (t.1,z)) t.2) :
    c.value (c.act (real A D a) f) t =
      fderiv ℝ (c.value f) t (a,c.coeff (real A D a) t) := by
  rw [product_derivative h₁ h₂]
  change c.value (c.act (A a + D a) f) t = _ + fderiv ℂ (fun z => c.value f (t.1,z)) t.2
    (c.coeff (A a + D a) t)
  rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, ha f t ht, hd f t ht,
    FieldChart.coeff_add, Pi.add_apply, map_add, ← delta_sum]
  unfold FieldChart.verticalTerm
  abel


variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {C : Z → Z → Z}
    {d : FiberFrame Z V C} {z : V} {p q : L} {r s : Z}

/-- A vertical coefficient described by a generator in reduction
coordinates on the reference fiber. -/
def Represents (d : FiberFrame Z V C) (c : FieldChart B F L E) (x : B) (j : V → F)
    (z : V) (p : L) (r : Z) : Prop :=
  (fun w => fderiv ℝ j w (d.field r w)) =ᶠ[𝓝 z] (fun y => c.coeff p (x,y)) ∘ j

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [Module ℝ L] [IsScalarTower ℝ ℂ L] in
theorem vertical_change {x : B} {j : V → F} (hj : ContDiffAt ℝ ∞ j z)
    (hz : z ∈ d.U) (ht : (x,j z) ∈ c.domain)
    (hp : c.Vertical p) (hq : c.Vertical q)
    (hp' : DifferentiableAt ℂ (fun y => c.coeff p (x,y)) (j z))
    (hq' : DifferentiableAt ℂ (fun y => c.coeff q (x,y)) (j z))
    (u : Represents d c x j z p r) (v : Represents d c x j z q s) :
    fderiv ℝ j z (d.field (C r s) z) = c.coeff ⁅p,q⁆ (x,j z) := by
  have h := transfer hj (hj.differentiableAt (by simp)) (d.diff_field hz r)
    (d.diff_field hz s) (hp'.restrictScalars ℝ) (hq'.restrictScalars ℝ) u v
  rw [d.lie hz, u.eq_of_nhds, v.eq_of_nhds, hp'.fderiv_restrictScalars ℝ,
    hq'.fderiv_restrictScalars ℝ] at h
  rw [FieldChart.coeff_lie, hp _ _ ht, hq _ _ ht]
  exact h

variable {M : B → B →L[ℝ] Z} {b : B} {g : B → B} {j : B × V → F}


omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem reg_horizontal (hz : z ∈ d.U) (hm : DifferentiableAt ℝ M b) (a : B) :
    DifferentiableAt ℝ (d.horizontal M a) (b,z) := by
  have h := (d.smooth z hz).comp (b,z) (differentiableAt_snd (𝕜 := ℝ))
  have h' := hm.comp (b,z) (differentiableAt_fst (𝕜 := ℝ))
  exact (differentiableAt_const a).prodMk (h.clm_apply (h'.clm_apply (differentiableAt_const a)))

/-- Coordinate change in a product chart, including its base map. -/
def change (g : B → B) (j : B × V → F) (t : B × V) := (g t.1,j t)

/-- First derivatives of the change of coordinates on the real lifts.
The base differential at the point is absorbed into the argument u. -/
def Related (d : FiberFrame Z V C) (M : B → B →L[ℝ] Z) (g : B → B) (j : B × V → F)
    (c : FieldChart B F L E) (A : B →ₗ[ℂ] L) (D : B →ₗ⋆[ℂ] L)
    (b : B) (z : V) (a u : B) : Prop :=
  (fun t => fderiv ℝ j t (d.horizontal M u t)) =ᶠ[𝓝 (b,z)]
    c.coeff (real A D a) ∘ change g j

theorem horizontal_change (hj : ContDiffAt ℝ ∞ j (b,z)) (hg : DifferentiableAt ℝ g b)
    (hz : z ∈ d.U) (hm : DifferentiableAt ℝ M b)
    (ht : change g j (b,z) ∈ c.domain)
    (ha : ∀ a, c.Lift true a (A a)) (hd : ∀ a, c.Lift false a (D a))
    (h₁ : ∀ a, DifferentiableAt ℝ (c.coeff (real A D a)) (change g j (b,z)))
    (h₂ : ∀ a, DifferentiableAt ℂ (fun y => c.coeff (real A D a) (g b,y)) (j (b,z)))
    {a a' u v : B} (hu : fderiv ℝ g b u = a) (hv : fderiv ℝ g b v = a')
    (U : Related d M g j c A D b z a u) (W : Related d M g j c A D b z a' v) :
    fderiv ℝ (fun y => j (b,y)) z (d.τ z (FiberFrame.curvature C M b u v)) =
      c.coeff ⁅real A D a,real A D a'⁆ (change g j (b,z)) := by
  have hj' := hj.differentiableAt (by simp)
  have hg' := hg.hasFDerivAt.comp (b,z) (hasFDerivAt_fst (𝕜 := ℝ))
  have hf := hg'.prodMk hj'.hasFDerivAt
  have h := transfer hj (show DifferentiableAt ℝ (change g j) (b,z) from hf.differentiableAt)
    (reg_horizontal hz hm u) (reg_horizontal hz hm v) (h₁ a) (h₁ a') U W
  have he (a u : B) (ha : fderiv ℝ g b u = a) (r : Related d M g j c A D b z a u) :
      fderiv ℝ (change g j) (b,z) (d.horizontal M u (b,z)) =
        (a,c.coeff (real A D a) (change g j (b,z))) := by
    unfold change
    erw [hf.fderiv]
    exact Prod.ext ha r.eq_of_nhds
  rw [d.curvature_formula (x := (b,z)) M hz hm, he _ _ hu U, he _ _ hv W] at h
  rw [FieldChart.coeff_lie, apply_real ht a (ha a) (hd a) _ (h₁ a') (h₂ a'),
    apply_real ht a' (ha a') (hd a') _ (h₁ a) (h₂ a)]
  have hl : HasFDerivAt (fun y => (b,y)) (ContinuousLinearMap.inr ℝ B V) z :=
    (hasFDerivAt_const b z).prodMk (hasFDerivAt_id z)
  erw [(hj'.hasFDerivAt.comp z hl).fderiv]
  exact h


open HamiltonianAction

variable {K Y : Type*} [Group K] [TopologicalSpace K] [ChartedSpace Z K]
    [TopologicalSpace Y] [ChartedSpace V Y] [MulAction K Y]
    {atlas : FieldAtlas B F L E ι} {ham : Submodule ℝ L}
    {lift : ham →ₗ[ℝ] Z} {δ : B →L[ℝ] B}

/-- A fiberwise change of coordinates from the smooth reduction
chart to one patch of the analytic field atlas at a given base point.
It identifies the values of the generators on the fiber and the
horizontal lifts on a neighborhood. -/
structure Comparison (K : Type*) [Group K] [TopologicalSpace K] [ChartedSpace Z K]
    [MulAction K Y] (atlas : FieldAtlas B F L E ι) (A : B →ₗ[ℂ] L) (D : B →ₗ⋆[ℂ] L)
    {ham : Submodule ℝ L} (lift : ham →ₗ[ℝ] Z)
    (M : B → B →L[ℝ] Z) (b : B) (δ : B →L[ℝ] B) (y : Y) where
  d : FiberFrame Z V (commutator K)
  z : V
  valid : z ∈ d.U
  pull : V →L[ℝ] V
  orbit : ∀ r, pull (d.τ z r) = fundamental K Z V y r
  index : ι
  g : B → B
  j : B × V → F
  mem : change g j (b,z) ∈ (atlas.patch index).domain
  smooth : ContDiffAt ℝ ∞ j (b,z)
  base : DifferentiableAt ℝ g b
  first : ∀ a, fderiv ℝ g b (δ a) = a
  injective : Function.Injective (fderiv ℝ (fun w => j (b,w)) z)
  vertical : ∀ p : ham, Represents d (atlas.patch index) (g b) (fun w => j (b,w)) z p (lift p)
  hol : ∀ p : ham, DifferentiableAt ℂ (fun w => (atlas.patch index).coeff p (g b,w)) (j (b,z))
  horizontal : ∀ a, Related d M g j (atlas.patch index) A D b z a (δ a)
  reg : ∀ a, DifferentiableAt ℝ ((atlas.patch index).coeff (real A D a)) (change g j (b,z))
  holLift : ∀ a, DifferentiableAt ℂ (fun w =>
    (atlas.patch index).coeff (real A D a) (g b,w)) (j (b,z))


namespace Comparison

omit [IsScalarTower ℝ ℂ F] in
/-- Read a generator in a chosen vertical frame. In the graph
presentation, τ is obtained from the vertical frame and the
differential of the fiber coordinate. -/
theorem value {y : Y} (i : Comparison (V := V) K atlas A D lift M b δ y)
    (τ : F → V) (ht : ∀ v, τ (fderiv ℝ (fun w => i.j (b,w)) i.z v) = i.pull v)
    (p : ham) :
    τ ((atlas.patch i.index).coeff p (i.g b,i.j (b,i.z))) =
      fundamental K Z V y (lift p) := by
  have hv := (i.vertical p).eq_of_nhds
  exact (congrArg τ hv.symm).trans ((ht _).trans (i.orbit _))

variable (h : ∀ y : Y, Comparison (V := V) K atlas A D lift M b δ y)
include h

/-- In a family of such coordinates covering the reference fiber, the
lift of the bracket acts by the commutator of the lifts. -/
theorem bracket (hp : p ∈ ham) (hq : q ∈ ham) (hpq : ⁅p,q⁆ ∈ ham)
    (sp : atlas.symbol p = 0) (sq : atlas.symbol q = 0) :
    action K Z Y V (lift ⟨⁅p,q⁆,hpq⟩) =
      action K Z Y V (commutator K (lift ⟨p,hp⟩) (lift ⟨q,hq⟩)) := by
  funext y
  let i := h y
  let j := fun w => i.j (b,w)
  have hj : ContDiffAt ℝ ∞ j i.z :=
    i.smooth.comp i.z (f := fun w => (b,w)) (contDiffAt_const.prodMk contDiffAt_id)
  have he := vertical_change hj i.valid (x := i.g b) i.mem
    (atlas.vertical sp i.index) (atlas.vertical sq i.index) (i.hol ⟨p,hp⟩) (i.hol ⟨q,hq⟩)
    (i.vertical ⟨p,hp⟩) (i.vertical ⟨q,hq⟩)
  have hv := (i.vertical ⟨⁅p,q⁆,hpq⟩).eq_of_nhds
  change fundamental K Z V y _ = fundamental K Z V y _
  rw [← i.orbit, ← i.orbit]
  exact congrArg i.pull (i.injective (hv.trans he.symm))

/-- The bracket of the real lifts acts through the curvature of the
single connection form in the reduction frame. -/
theorem curvature (ha : ∀ a, atlas.symbol (A a) = (a,0))
    (hd : ∀ a, atlas.symbol (D a) = (0,a))
    (hm : DifferentiableAt ℝ M b) (a a' : B)
    (hp : ⁅real A D a,real A D a'⁆ ∈ ham) :
    action K Z Y V (lift ⟨⁅real A D a,real A D a'⁆,hp⟩) =
      action K Z Y V (FiberFrame.curvature (commutator K) M b (δ a) (δ a')) := by
  funext y
  let i := h y
  have he := horizontal_change i.smooth i.base i.valid hm i.mem
    (fun a => atlas.lift10 (ha a) i.index) (fun a => atlas.lift01 (hd a) i.index)
    i.reg i.holLift (i.first a) (i.first a') (i.horizontal a) (i.horizontal a')
  have hv := (i.vertical ⟨⁅real A D a,real A D a'⁆,hp⟩).eq_of_nhds
  change fundamental K Z V y _ = fundamental K Z V y _
  rw [← i.orbit, ← i.orbit]
  exact congrArg i.pull (i.injective (hv.trans he.symm))

end Comparison


variable {G P Q S X R : Type*} [Group G] [MulAction K P] [MulAction G Q] [MulAction G Y]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [NormedAddCommGroup R]
    [NormedSpace ℝ R] [ChartedSpace R X]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [ContinuousSMul K Y] [FiniteDimensional ℝ Z]
    {T : Coupling.Associated.Bundle K Z Y V G P Q S X R B}

/-- The principal-curvature test used in the graph factor follows
from coordinate changes with the prescribed infinitesimal action. -/
theorem principal (i : Chart T) {x : X} (hx : x ∈ i.c.source)
    (h : ∀ y : Y, Comparison (V := V) K atlas A D lift i.M (i.c x).1 (i.baseD x) y)
    (ha : ∀ a, atlas.symbol (A a) = (a,0)) (hd : ∀ a, atlas.symbol (D a) = (0,a))
    (a a' : B) (hp : ⁅real A D a,real A D a'⁆ ∈ ham) :
    action K Z Y V (lift ⟨⁅real A D a,real A D a'⁆,hp⟩) =
      fields K P Z Y V (T.curv a a') (i.r (T.f x)) := by
  rw [i.curvature x hx]
  exact Comparison.curvature h ha hd ((i.conn x hx).differentiableAt (by simp)) a a' hp

end NonlinearBKNMorphism.Graphs.Hamiltonian.ReductionFrames
