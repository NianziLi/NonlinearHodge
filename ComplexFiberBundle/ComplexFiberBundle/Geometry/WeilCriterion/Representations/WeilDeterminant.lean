import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRemak
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilLiftedLogs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Jacobi's formula for the determinant line in a curve chart -/

noncomputable section

open Topology TopologicalSpace Filter Polynomial
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The determinant viewed as a holomorphic function on endomorphisms. -/
theorem differentiable_end_det :
    Differentiable ℂ (fun T : V →L[ℂ] V => LinearMap.det T.toLinearMap) := by
  classical
  let b := Module.finBasis ℂ V
  let n := Fin (Module.finrank ℂ V)
  let m (T : V →L[ℂ] V) := LinearMap.toMatrix b b T.toLinearMap
  have entry (i j : n) : Differentiable ℂ (fun T => m T i j) := by
    let c : V →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
    have hd : Differentiable ℂ (fun T : V →L[ℂ] V => c (T (b j))) :=
      c.differentiable.comp (ContinuousLinearMap.apply ℂ V (b j)).differentiable
    simpa only [m, LinearMap.toMatrix_apply] using! hd
  have prod (σ : Equiv.Perm n) (s : Finset n) :
      Differentiable ℂ (fun T => ∏ i ∈ s, m T (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const _
    | insert i s h ih =>
      simp only [Finset.prod_insert h]
      exact (entry (σ i) i).mul ih
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ => (prod σ Finset.univ).const_mul _

/-- The coefficient of the linear term of the determinant at the identity
computes the directional derivative, including in rank zero. -/
theorem hasDerivAt_end_det_one (U : V →L[ℂ] V) :
    HasDerivAt (fun t : ℂ => LinearMap.det (1 + t • U.toLinearMap))
      (LinearMap.trace ℂ V U.toLinearMap) 0 := by
  let b := Module.finBasis ℂ V
  let M := LinearMap.toMatrix b b U.toLinearMap
  let p := Matrix.det (1 + (X : ℂ[X]) • M.map C)
  have h (t : ℂ) : p.eval t = LinearMap.det (1 + t • U.toLinearMap) := by
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one]
    unfold p
    rw [← coe_evalRingHom, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [M, hij, Matrix.one_apply] <;> exact mul_comm _ _
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← Matrix.derivative_det_one_add_X_smul]
  exact (p.hasDerivAt 0).congr_of_eventuallyEq (Eventually.of_forall fun t => (h t).symm)

/-- Jacobi's formula at a point supplied with a left inverse. -/
theorem fderiv_end_det (A B U : V →L[ℂ] V) (hBA : B.comp A = ContinuousLinearMap.id ℂ V) :
    fderiv ℂ (fun T : V →L[ℂ] V => LinearMap.det T.toLinearMap) A U =
      LinearMap.trace ℂ V (U.comp B).toLinearMap * LinearMap.det A.toLinearMap := by
  let d := fun T : V →L[ℂ] V => LinearMap.det T.toLinearMap
  have hline : HasDerivAt (fun t : ℂ => A + t • U) U 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℂ)).smul_const U).const_add A
  have hd : HasFDerivAt d (fderiv ℂ d A) (A + (0 : ℂ) • U) := by
    rw [zero_smul, add_zero]
    exact (differentiable_end_det A).hasFDerivAt
  apply (hd.comp_hasDerivAt 0 hline).unique
  refine ((hasDerivAt_end_det_one (U.comp B)).mul_const (LinearMap.det A.toLinearMap)).congr_of_eventuallyEq ?_
  filter_upwards with t
  rw [← LinearMap.det_comp]
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro w
  have hw : B (A w) = w := DFunLike.congr_fun hBA w
  change A w + t • U w = A w + t • U (B (A w))
  rw [hw]

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
local notation "IC" => 𝓘(ℂ, ℂ)

/-- The logarithmic differential of the determinant line is the trace of
the matrix logarithmic differential in the same base coordinates. -/
theorem Bundle.dLogDet (A : Bundle O V) (e : CurveFrames O J)
    (logs : LineTransitionLogs (E := ℂ) O)
    (h : ∀ i j s, s ∈ O i → s ∈ O j →
      (logs.transition i j s : ℂ) = LinearMap.det (A.T i j s).toLinearMap)
    (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (v : ℂ) :
    e.D i (logs.log i j) s v =
      LinearMap.trace ℂ V ((e.D i (A.T i j) s v).comp (A.T j i s)).toLinearMap := by
  have hn : (O i ∩ O j : Set S) ∈ 𝓝 s := ((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩
  let d := fun T : V →L[ℂ] V => LinearMap.det T.toLinearMap
  have eq : (fun t => (logs.transition i j t : ℂ)) =ᶠ[𝓝 s] d ∘ A.T i j := by
    filter_upwards [hn] with t ht
    exact h i j t ht.1 ht.2
  have ht := (A.hol i j).mdifferentiableAt hn
  have hd : MDifferentiableAt 𝓘(ℂ,V →L[ℂ] V) IC d (A.T i j s) :=
    (differentiable_end_det _).mdifferentiableAt
  have hBA : (A.T j i s).comp (A.T i j s) = ContinuousLinearMap.id ℂ V := by
    apply ContinuousLinearMap.ext
    intro w
    exact (A.cocycle i j i s hi hj hi w).trans (A.refl i s hi w)
  erw [e.D_eq_mfderiv hi ((logs.holomorphic i j).mdifferentiableAt hn),
    logs.mfderiv_log_eq i j hi hj, eq.mfderiv_eq (I := IC) (I' := IC),
    mfderiv_comp s hd ht, mfderiv_eq_fderiv, e.D_eq_mfderiv hi ht]
  let w := mfderiv IC IC (e.chart i).symm (e.chart i s) v
  let U : V →L[ℂ] V := mfderiv IC 𝓘(ℂ,V →L[ℂ] V) (A.T i j) s w
  change (logs.transition i j s : ℂ)⁻¹ * fderiv ℂ d (A.T i j s) U =
    LinearMap.trace ℂ V (U.comp (A.T j i s)).toLinearMap
  rw [fderiv_end_det _ _ _ hBA, ← h i j s hi hj, mul_comm _ (logs.transition i j s : ℂ),
    inv_mul_cancel_left₀ (logs.transition i j s).ne_zero]

omit [FiniteDimensional ℂ V] in
/-- The determinant transitions form a scalar cocycle by multiplicativity. -/
theorem Bundle.det_cocycle (A : Bundle O V)
    (i j k : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
    LinearMap.det (A.T i j s).toLinearMap * LinearMap.det (A.T j k s).toLinearMap =
      LinearMap.det (A.T i k s).toLinearMap := by
  rw [mul_comm, ← LinearMap.det_comp]
  exact congrArg LinearMap.det (LinearMap.ext (A.cocycle i j k s hi hj hk))

omit [FiniteDimensional ℂ V] in
theorem Bundle.det_ne_zero (A : Bundle O V) (i j : ι) (s : S)
    (hi : s ∈ O i) (hj : s ∈ O j) : LinearMap.det (A.T i j s).toLinearMap ≠ 0 := by
  have hh := A.det_cocycle i j i s hi hj hi
  rw [show (A.T i i s).toLinearMap = LinearMap.id from LinearMap.ext (A.refl i s hi),
    LinearMap.det_id] at hh
  exact left_ne_zero_of_mul (hh ▸ one_ne_zero)

section Lifts

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {O : ι → Opens S}

/-- Simply connected nonempty double intersections suffice to construct
the logarithms of the determinant transitions of any vector bundle. -/
theorem Bundle.exists_detLogs (A : Bundle O V)
    (sc : ∀ i j, ((O i : Set S) ∩ O j).Nonempty →
      SimplyConnectedSpace ↥((O i : Set S) ∩ O j)) :
    ∃ logs : LineTransitionLogs (E := ℂ) O, ∀ i j s, s ∈ O i → s ∈ O j →
      (logs.transition i j s : ℂ) = LinearMap.det (A.T i j s).toLinearMap := by
  classical
  letI : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  let g (i j : ι) (s : S) := if h : s ∈ ((O i : Set S) ∩ O j)
    then Units.mk0 _ (A.det_ne_zero i j s h.1 h.2) else 1
  have eq (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) :
      (g i j s : ℂ) = LinearMap.det (A.T i j s).toLinearMap := by
    rw [show g i j s = _ from dif_pos (show s ∈ ((O i : Set S) ∩ O j) from ⟨hi,hj⟩)]
    rfl
  have hol (i j : ι) :
      MDifferentiableOn IC IC (fun s => (g i j s : ℂ)) (O i ∩ O j) := by
    intro s hs
    have hn := ((O i).isOpen.inter (O j).isOpen).mem_nhds hs
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply ((differentiable_end_det (A.T i j s)).comp_mdifferentiableAt
      ((A.hol i j).mdifferentiableAt hn)).congr_of_eventuallyEq
    filter_upwards [hn] with t ht
    exact eq i j t ht.1 ht.2
  have cont (i j : ι) : ContinuousOn (g i j) (O i ∩ O j) :=
    Units.isEmbedding_val₀.isInducing.continuousOn_iff.mpr (hol i j).continuousOn
  choose t ht hp using fun i j =>
    LiftedTransitions.exists_on_overlap complexExponentialCover_covering
      complexExponentialCover_surjective ((O i).isOpen.inter (O j).isOpen) (sc i j) (cont i j)
  let l (i j : ι) (s : S) := Multiplicative.toAdd (t i j s)
  have exp (i j : ι) (s : S) (hs : s ∈ (O i ∩ O j : Set S)) :
      Complex.exp (l i j s) = (g i j s : ℂ) :=
    congrArg (fun u : ℂˣ => (u : ℂ)) (hp i j s hs)
  refine ⟨⟨g, ?_, l, ?_, fun i j s hi hj => exp i j s ⟨hi,hj⟩⟩, eq⟩
  · intro i j k s hi hj hk
    apply Units.ext
    rw [Units.val_mul, eq i j s hi hj, eq j k s hj hk, eq i k s hi hk]
    exact A.det_cocycle i j k s hi hj hk
  · intro i j
    exact LiftedTransitions.holomorphic_log_of_exp ((O i).isOpen.inter (O j).isOpen)
      (hol i j) (ht i j) (exp i j)

end Lifts

end NonlinearHodge.PaperGeometry.Weil.Remak
