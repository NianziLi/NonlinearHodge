import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Li–Sheng, arXiv:2602.13838v3, §6.1, Definition 6.3.
The difference of two Dolbeault operators must be read in the vertical
bundle before applying the twisting map. We establish the underlying
statement for a smooth short exact sequence with a reference splitting.
-/

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Twisting

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

/-- The standard complex model fiber of rank `r`. -/
abbrev SplittingModel (r : ℕ) := Fin r → ℂ

/-- Use the bundle trivialization centered at `x`. Outside its open base
set we use the trivialization centered at `y` to obtain a total family of
linear equivalences. The smoothness test uses only its germ at `x`. -/
def splittingFrame {X : Type*} [TopologicalSpace X] (r : ℕ)
    (A : X → Type*) [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, TopologicalSpace (A x)]
    [TopologicalSpace (TotalSpace (SplittingModel r) A)]
    [FiberBundle (SplittingModel r) A] [VectorBundle ℂ (SplittingModel r) A]
    (x y : X) : A y ≃ₗ[ℂ] SplittingModel r := by
  classical
  let t := trivializationAt (SplittingModel r) A x
  exact
    if hy : y ∈ t.baseSet then
      (t.continuousLinearEquivAt ℂ y hy).toLinearEquiv
    else
      ((trivializationAt (SplittingModel r) A y).continuousLinearEquivAt ℂ y
        (FiberBundle.mem_baseSet_trivializationAt' y)).toLinearEquiv

/-- Matrix of a complex-linear fiber map in two complex frames. We take
real scalars after changing frames to express smooth dependence on the base. -/
def inSplittingFrames {A : Type*} {B : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {r t : ℕ} (a : A ≃ₗ[ℂ] SplittingModel r) (b : B ≃ₗ[ℂ] SplittingModel t)
    (f : A →ₗ[ℂ] B) : SplittingModel r →L[ℝ] SplittingModel t :=
  LinearMap.toContinuousLinearMap
    ((b.toLinearMap.comp (f.comp a.symm.toLinearMap)).restrictScalars ℝ)

/-- Smoothness of a fiberwise complex-linear morphism in local bundle
charts. In the base chart at every point, its matrix is real `C^∞` within
the range of the model with corners. -/
def IsSmoothComplexBundleMap
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ M H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (r t : ℕ) {A : X → Type*} {B : X → Type*}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, TopologicalSpace (A x)]
    [TopologicalSpace (TotalSpace (SplittingModel r) A)]
    [FiberBundle (SplittingModel r) A] [VectorBundle ℂ (SplittingModel r) A]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)]
    [TopologicalSpace (TotalSpace (SplittingModel t) B)]
    [FiberBundle (SplittingModel t) B] [VectorBundle ℂ (SplittingModel t) B]
    (f : ∀ x, A x →ₗ[ℂ] B x) : Prop :=
  ∀ x : X, ContDiffWithinAt ℝ ∞
    (fun z : M =>
      let y := (extChartAt I x).symm z
      inSplittingFrames (splittingFrame r A x y) (splittingFrame t B x y) (f y))
    (Set.range I) (extChartAt I x x)

private def splittingBlock {rV rQ rE : ℕ}
    (J : SplittingModel rV →L[ℝ] SplittingModel rQ)
    (S₀ : SplittingModel rE →L[ℝ] SplittingModel rQ) :
    (SplittingModel rV × SplittingModel rE) →L[ℝ] SplittingModel rQ :=
  J.comp (ContinuousLinearMap.fst ℝ (SplittingModel rV) (SplittingModel rE)) +
    S₀.comp (ContinuousLinearMap.snd ℝ (SplittingModel rV) (SplittingModel rE))

section FiberAlgebra

variable {V : Type*} {Q : Type*} {E : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
  [AddCommGroup E] [Module ℂ E] {rV rQ rE : ℕ}

/-- The reference splitting gives a complement to the vertical image.
The first component of the inverse on the kernel is the inverse of `j`. -/
private theorem splittingBlock_invertible
    (a : V ≃ₗ[ℂ] SplittingModel rV) (b : Q ≃ₗ[ℂ] SplittingModel rQ)
    (c : E ≃ₗ[ℂ] SplittingModel rE)
    (j : V →ₗ[ℂ] Q) (p : Q →ₗ[ℂ] E) (s₀ : E →ₗ[ℂ] Q)
    (hinj : Function.Injective j)
    (hexact : ∀ w : Q, p w = 0 ↔ ∃ v : V, j v = w)
    (hsplit : ∀ e : E, p (s₀ e) = e) :
    (splittingBlock (inSplittingFrames a b j) (inSplittingFrames c b s₀)).IsInvertible := by
  let T := splittingBlock (inSplittingFrames a b j) (inSplittingFrames c b s₀)
  have hz (v : V) : p (j v) = 0 := (hexact _).mpr ⟨v, rfl⟩
  have hval (v : SplittingModel rV) (e : SplittingModel rE) :
      T (v, e) = b (j (a.symm v) + s₀ (c.symm e)) :=
    (map_add b (j (a.symm v)) (s₀ (c.symm e))).symm
  have hbij : Function.Bijective T := by
    constructor
    · rintro ⟨v, x⟩ ⟨w, y⟩ h
      simp only [hval] at h
      have hq := b.injective h
      have hbase := congrArg p hq
      simp only [map_add, hz, hsplit, zero_add] at hbase
      have hxy : x = y := c.symm.injective hbase
      subst y
      have hvw : v = w := a.symm.injective (hinj (add_right_cancel hq))
      subst w
      rfl
    · intro w
      let q := b.symm w
      have hk : p (q - s₀ (p q)) = 0 := by
        rw [map_sub, hsplit, sub_self]
      obtain ⟨v, hv⟩ := (hexact _).mp hk
      refine ⟨(a v, c (p q)), ?_⟩
      rw [hval, a.symm_apply_apply, c.symm_apply_apply, hv, sub_add_cancel]
      exact b.apply_symm_apply w
  refine ⟨(LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rfl

private theorem translation_in_frames
    (a : V ≃ₗ[ℂ] SplittingModel rV) (b : Q ≃ₗ[ℂ] SplittingModel rQ)
    (c : E ≃ₗ[ℂ] SplittingModel rE)
    (j : V →ₗ[ℂ] Q) (s₀ : E →ₗ[ℂ] Q) (u : E →ₗ[ℂ] V) :
    inSplittingFrames c b (s₀ + j.comp u) =
      inSplittingFrames c b s₀ +
        (inSplittingFrames a b j).comp (inSplittingFrames c a u) := by
  apply ContinuousLinearMap.ext
  intro w
  change b (s₀ (c.symm w) + j (u (c.symm w))) =
    b (s₀ (c.symm w)) + b (j (a.symm (a (u (c.symm w)))))
  rw [map_add, a.symm_apply_apply]

end FiberAlgebra

private theorem invertible_apply_cancel {A : Type*} {B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : A →L[ℝ] B} (h : T.IsInvertible) (z : A) :
    T.inverse (T z) = z := by
  rcases h with ⟨e, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply z

/-- In coordinates the block map sends `(U w, w)` to `S w`.
Smooth inversion of the block therefore recovers the vertical coordinate
of an arbitrary smooth translated map. -/
private theorem smooth_translation_in_frames_iff
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {D : Set M} {z : M} {rV rQ rE : ℕ}
    {J : M → SplittingModel rV →L[ℝ] SplittingModel rQ}
    {S₀ S : M → SplittingModel rE →L[ℝ] SplittingModel rQ}
    {U : M → SplittingModel rE →L[ℝ] SplittingModel rV}
    (hJ : ContDiffWithinAt ℝ ∞ J D z)
    (hS₀ : ContDiffWithinAt ℝ ∞ S₀ D z)
    (hiso : ∀ y, (splittingBlock (J y) (S₀ y)).IsInvertible)
    (hident : ∀ y, S y = S₀ y + (J y).comp (U y)) :
    ContDiffWithinAt ℝ ∞ S D z ↔ ContDiffWithinAt ℝ ∞ U D z := by
  constructor
  · intro hS
    let P := ContinuousLinearMap.fst ℝ (SplittingModel rV) (SplittingModel rE)
    let R := ContinuousLinearMap.snd ℝ (SplittingModel rV) (SplittingModel rE)
    let T := fun y => splittingBlock (J y) (S₀ y)
    have hP : ContDiffWithinAt ℝ ∞ (fun _ : M => P) D z :=
      contDiff_const.contDiffWithinAt
    have hR : ContDiffWithinAt ℝ ∞ (fun _ : M => R) D z :=
      contDiff_const.contDiffWithinAt
    have hT : ContDiffWithinAt ℝ ∞ T D z :=
      (hJ.clm_comp hP).add (hS₀.clm_comp hR)
    have hInvAt : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (T z) :=
      (hiso z).contDiffAt_map_inverse
    have hInv : ContDiffWithinAt ℝ ∞ (ContinuousLinearMap.inverse ∘ T) D z :=
      hInvAt.comp_contDiffWithinAt z hT
    have hread : U = (fun y => P.comp ((T y).inverse.comp (S y))) := by
      funext y
      apply ContinuousLinearMap.ext
      intro w
      have hgraph : T y (U y w, w) = S y w := by
        rw [hident y]
        exact add_comm (J y (U y w)) (S₀ y w)
      have hc : (T y).inverse (T y (U y w, w)) = (U y w, w) :=
        invertible_apply_cancel (hiso y) _
      rw [hgraph] at hc
      exact (congrArg Prod.fst hc).symm
    rw [hread]
    exact hP.clm_comp (hInv.clm_comp hS)
  · intro hU
    have hS : S = (fun y => S₀ y + (J y).comp (U y)) := funext hident
    rw [hS]
    exact hS₀.add (hJ.clm_comp hU)

/-- Vertical coordinates for splittings of a smooth short exact sequence
of complex vector bundles. Exactness is expressed fiberwise by injectivity
and the equality of the image with the kernel. Surjectivity follows from
`hsplit`. Every splitting has a unique vertical coordinate. Conversely,
every vertical coordinate translates the reference splitting to a splitting,
and the translation preserves and reflects smoothness. -/
theorem verticalCoordinatesOfSplittings
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ M H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (rV rQ rE : ℕ) {V : X → Type*} {Q : X → Type*} {E : X → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace (SplittingModel rV) V)]
    [FiberBundle (SplittingModel rV) V]
    [VectorBundle ℂ (SplittingModel rV) V] [VectorBundle ℝ (SplittingModel rV) V]
    [ContMDiffVectorBundle ∞ (SplittingModel rV) V I]
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℂ (Q x)]
    [∀ x, Module ℝ (Q x)] [∀ x, IsScalarTower ℝ ℂ (Q x)]
    [∀ x, TopologicalSpace (Q x)]
    [TopologicalSpace (TotalSpace (SplittingModel rQ) Q)]
    [FiberBundle (SplittingModel rQ) Q]
    [VectorBundle ℂ (SplittingModel rQ) Q] [VectorBundle ℝ (SplittingModel rQ) Q]
    [ContMDiffVectorBundle ∞ (SplittingModel rQ) Q I]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
    [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace (SplittingModel rE) E)]
    [FiberBundle (SplittingModel rE) E]
    [VectorBundle ℂ (SplittingModel rE) E] [VectorBundle ℝ (SplittingModel rE) E]
    [ContMDiffVectorBundle ∞ (SplittingModel rE) E I]
    (j : ∀ x, V x →ₗ[ℂ] Q x) (p : ∀ x, Q x →ₗ[ℂ] E x)
    (s₀ : ∀ x, E x →ₗ[ℂ] Q x)
    (hj : IsSmoothComplexBundleMap I rV rQ j)
    (_hp : IsSmoothComplexBundleMap I rQ rE p)
    (hs₀ : IsSmoothComplexBundleMap I rE rQ s₀)
    (hinj : ∀ x, Function.Injective (j x))
    (hexact : ∀ x (w : Q x), p x w = 0 ↔ ∃ v : V x, j x v = w)
    (hsplit : ∀ x (e : E x), p x (s₀ x e) = e) :
    (∀ s : ∀ x, E x →ₗ[ℂ] Q x,
      (∀ x (e : E x), p x (s x e) = e) →
        ∃! u : ∀ x, E x →ₗ[ℂ] V x,
          s = (fun x => s₀ x + (j x).comp (u x))) ∧
    (∀ u : ∀ x, E x →ₗ[ℂ] V x,
      (∀ x (e : E x), p x (s₀ x e + j x (u x e)) = e) ∧
      (IsSmoothComplexBundleMap I rE rQ (fun x => s₀ x + (j x).comp (u x)) ↔
        IsSmoothComplexBundleMap I rE rV u)) := by
  constructor
  · intro s hs
    have hdiff (x : X) (e : E x) :
        ∃ v : V x, j x v = (s x - s₀ x) e := by
      apply (hexact x _).mp
      rw [LinearMap.sub_apply, map_sub, hs x e, hsplit x e, sub_self]
    let w (x : X) (e : E x) : V x := Classical.choose (hdiff x e)
    have hw (x : X) (e : E x) : j x (w x e) = (s x - s₀ x) e :=
      Classical.choose_spec (hdiff x e)
    let u (x : X) : E x →ₗ[ℂ] V x :=
      { toFun := w x
        map_add' := by
          intro a b
          apply hinj x
          simp only [hw, map_add]
        map_smul' := by
          intro z a
          change w x (z • a) = z • w x a
          apply hinj x
          simp only [hw, map_smul] }
    have hrep : s = (fun x => s₀ x + (j x).comp (u x)) := by
      funext x
      apply LinearMap.ext
      intro e
      change s x e = s₀ x e + j x (w x e)
      rw [hw, LinearMap.sub_apply, add_comm, sub_add_cancel]
    refine ⟨u, hrep, ?_⟩
    intro v hv
    funext x
    apply LinearMap.ext
    intro e
    have hh : s₀ x e + j x (v x e) = s₀ x e + j x (u x e) :=
      congrArg (fun f : (∀ y, E y →ₗ[ℂ] Q y) => f x e)
        ((Eq.symm hv).trans hrep)
    exact hinj x (add_left_cancel hh)
  · intro u
    constructor
    · intro x e
      have hz : p x (j x (u x e)) = 0 :=
        (hexact x _).mpr ⟨u x e, rfl⟩
      rw [map_add, hsplit, hz, add_zero]
    · unfold IsSmoothComplexBundleMap
      apply forall_congr'
      intro x
      refine smooth_translation_in_frames_iff (hj x) (hs₀ x) ?_ ?_
      · intro z
        let y := (extChartAt I x).symm z
        exact splittingBlock_invertible
          (splittingFrame rV V x y) (splittingFrame rQ Q x y)
          (splittingFrame rE E x y) (j y) (p y) (s₀ y)
          (hinj y) (hexact y) (hsplit y)
      · intro z
        let y := (extChartAt I x).symm z
        exact translation_in_frames
          (splittingFrame rV V x y) (splittingFrame rQ Q x y)
          (splittingFrame rE E x y) (j y) (s₀ y) (u y)

end ComplexFiberBundle.Geometry.Twisting

end
