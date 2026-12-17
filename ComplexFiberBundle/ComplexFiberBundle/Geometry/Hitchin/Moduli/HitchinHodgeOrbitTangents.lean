import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinOrbitTangent
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinHodgeSplit
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Solution-curve representatives from the Hilbert deformation complex -/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section SolutionCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {solution : E → Prop} {x : Subtype solution}

local notation "IT" => 𝓘(ℂ,ℂ)
local notation "IE" => 𝓘(ℂ,E)

/-- A differentiable ambient curve that solves the equation near the
origin gives a solution-valued curve with the same derivative. -/
def SolutionCurveAt.ofLocalSolution (p : ℂ → E) (center : p 0 = x.val)
    (solves : ∀ᶠ t in 𝓝 0, solution (p t)) (smooth : DifferentiableAt ℂ p 0) :
    SolutionCurveAt (E := E) x := by
  classical
  let F : ℂ → Subtype solution := fun t => if h : solution (p t) then ⟨p t,h⟩ else x
  have centerF : F 0 = x := by
    apply Subtype.ext
    change (if h : solution (p 0) then (⟨p 0,h⟩ : Subtype solution) else x).val = x.val
    exact dif_pos solves.self_of_nhds ▸ center
  have eq : Subtype.val ∘ F =ᶠ[𝓝 0] p := by
    filter_upwards [solves] with t ht
    change (if h : solution (p t) then (⟨p t,h⟩ : Subtype solution) else x).val = p t
    rw [dif_pos ht]
  exact ⟨F,centerF,mdifferentiableAt_iff_differentiableAt.mpr (smooth.congr_of_eventuallyEq eq)⟩

theorem SolutionCurveAt.ofLocalSolution_germ (p : ℂ → E) (center : p 0 = x.val)
    (solves : ∀ᶠ t in 𝓝 0, solution (p t)) (smooth : DifferentiableAt ℂ p 0) :
    Subtype.val ∘ (SolutionCurveAt.ofLocalSolution p center solves smooth).curve =ᶠ[𝓝 0] p := by
  classical
  filter_upwards [solves] with t ht
  change (if h : solution (p t) then (⟨p t,h⟩ : Subtype solution) else x).val = p t
  rw [dif_pos ht]

theorem SolutionCurveAt.ofLocalSolution_velocity (p : ℂ → E) (center : p 0 = x.val)
    (solves : ∀ᶠ t in 𝓝 0, solution (p t)) (smooth : DifferentiableAt ℂ p 0) :
    (SolutionCurveAt.ofLocalSolution p center solves smooth).velocity = fderiv ℂ p 0 1 := by
  unfold SolutionCurveAt.velocity
  rw [mfderiv_eq_fderiv,(SolutionCurveAt.ofLocalSolution_germ p center solves smooth).fderiv_eq]
  rfl

end SolutionCurves

section LocalProduct

variable {Q E L U : Type*} [Group Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [NormedAddCommGroup U] [NormedSpace ℂ U]
  {solution : E → Prop} [MulAction Q (Subtype solution)]
  {x : Subtype solution} {n : WithTop ℕ∞}

local notation "π" => orbitMk (G := Q) (X := Subtype solution)

/-- The section of the implicit solution product and the local
gauge chart realize the two terms of the tangent decomposition by
actual solution curves. -/
theorem OrbitTangentRepresentative.exists_ofSolutionProduct
    (act : L × E → E) (group : L → Q) (group_zero : group 0 = 1)
    (agrees : (fun ξ => act (ξ,x.val)) =ᶠ[𝓝 (0 : L)] fun ξ => (group ξ • x).val)
    {T : U →L[ℂ] E} (P : SolutionProduct n act solution x.val T)
    (identity : ∀ᶠ u in 𝓝 (0 : U), act (0,P.sectionMap u) = P.sectionMap u)
    (D₀ : L →L[ℂ] E) (action_derivative : HasFDerivAt (fun ξ => act (ξ,x.val)) D₀ 0)
    (ξ : L) (h : U) {v : E} (decomposition : v = D₀ ξ + T h) :
    ∃ a : OrbitTangentRepresentative (G := Q) x v,
      Subtype.val ∘ a.path.curve =ᶠ[𝓝 0] fun t : ℂ => P.sectionMap (t • h) := by
  let Th := (ContinuousLinearMap.id ℂ ℂ).smulRight h
  let Tξ := (ContinuousLinearMap.id ℂ ℂ).smulRight ξ
  let p : ℂ → E := P.sectionMap ∘ Th
  have center : p 0 = x.val := by simp [p,P.section_at]
  have nearH : Tendsto Th (𝓝 (0 : ℂ)) (𝓝 (0 : U)) := by
    simpa only [map_zero] using Th.continuous.continuousAt (x := (0 : ℂ)).tendsto
  have nearProduct : Tendsto (fun t : ℂ => ((0 : L),Th t)) (𝓝 0) (𝓝 ((0,0) : L × U)) :=
    tendsto_const_nhds.prodMk_nhds nearH
  have sol : ∀ᶠ t in 𝓝 0, solution (p t) := by
    filter_upwards [nearProduct.eventually P.parametrizes,nearH.eventually identity] with t ht he
    change solution (P.sectionMap (Th t))
    rw [← he]
    exact ht.1
  have dp : HasFDerivAt p (T.comp Th) 0 :=
    (show HasFDerivAt P.sectionMap T (Th 0) by simpa only [map_zero] using P.section_derivative).comp 0 Th.hasFDerivAt
  let c := SolutionCurveAt.ofLocalSolution p center sol dp.differentiableAt
  have cv : c.velocity = T h := by
    rw [SolutionCurveAt.ofLocalSolution_velocity,dp.fderiv]
    change T ((1 : ℂ) • h) = T h
    rw [one_smul]
  have nearG : Tendsto Tξ (𝓝 (0 : ℂ)) (𝓝 (0 : L)) := by
    simpa only [map_zero] using Tξ.continuous.continuousAt (x := (0 : ℂ)).tendsto
  let g : ℂ → Q := group ∘ Tξ
  have atZero : g 0 = 1 := by simp [g,group_zero]
  have dg₀ : HasFDerivAt (fun t : ℂ => act (Tξ t,x.val)) (D₀.comp Tξ) 0 :=
    (show HasFDerivAt (fun ξ => act (ξ,x.val)) D₀ (Tξ 0) by
      simpa only [map_zero] using action_derivative).comp 0 Tξ.hasFDerivAt
  have dg : HasFDerivAt (fun t : ℂ => (g t • x : Subtype solution).val) (D₀.comp Tξ) 0 := by
    apply dg₀.congr_of_eventuallyEq
    filter_upwards [nearG.eventually agrees] with t ht
    exact ht.symm
  let d := SolutionCurveAt.ofGaugePath g atZero dg.hasMFDerivAt.mdifferentiableAt
  refine ⟨⟨c,d,?_,SolutionCurveAt.ofGaugePath_constant g atZero dg.hasMFDerivAt.mdifferentiableAt⟩,
    SolutionCurveAt.ofLocalSolution_germ p center sol dp.differentiableAt⟩
  have dv : d.velocity = D₀ ξ := by
    change mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (fun t : ℂ => (g t • x : Subtype solution).val)
      (0 : ℂ) (1 : ℂ) = _
    rw [mfderiv_eq_fderiv,dg.fderiv]
    change D₀ ((1 : ℂ) • ξ) = D₀ ξ
    rw [one_smul]
  rw [cv,dv,add_comm]
  exact decomposition

end LocalProduct

section Hilbert

variable {L V F E : Type*}
  [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (D : HilbertDeformation (𝕜 := ℂ) L V F)

/-- A cocycle in the bounded deformation complex decomposes into
a harmonic vector and an infinitesimal gauge vector. -/
theorem HilbertDeformation.exists_harmonic_gauge_of_residual_eq_zero
    {v : V} (hv : D.residual v = 0) :
    ∃ ξ h, v = D.gauge ξ + D.harmonicInclusion h := by
  let p := D.coordinates.symm v
  have eq : D.gauge p.1 + D.harmonicInclusion p.2.1 + (p.2.2 : V) = v :=
    (D.coordinates_apply p).symm.trans (D.coordinates.apply_symm_apply v)
  have harmonic_zero : D.residual (D.harmonicInclusion p.2.1) = 0 := p.2.1.val.property
  have normal_zero : D.residual (p.2.2 : V) = 0 := by
    have e := congrArg D.residual eq
    simpa only [map_add,D.complex,harmonic_zero,zero_add,hv] using e
  have hz : (p.2.2 : V) = 0 := by
    have h : (p.2.2 : V) ∈ D.Kernel ⊓ D.Kernelᗮ := ⟨normal_zero,p.2.2.property⟩
    rwa [Submodule.inf_orthogonal_eq_bot,Submodule.mem_bot] at h
  exact ⟨p.1,p.2.1,by simpa only [hz,add_zero] using eq.symm⟩

/-- In a configuration model identified with the Hilbert deformation
space, the linearized equation suffices for the solution-curve
representatives used in the Higgs bracket calculation. -/
theorem OrbitTangentRepresentative.exists_ofHilbertCocycle
    {Q : Type*} [Group Q] {solution : E → Prop} [MulAction Q (Subtype solution)]
    {n : WithTop ℕ∞} (x : Subtype solution) (e : V ≃L[ℂ] E)
    (act : L × E → E) (group : L → Q) (group_zero : group 0 = 1)
    (agrees : (fun ξ => act (ξ,x.val)) =ᶠ[𝓝 (0 : L)] fun ξ => (group ξ • x).val)
    (P : SolutionProduct n act solution x.val
      (e.toContinuousLinearMap.comp D.harmonicInclusion))
    (identity : ∀ᶠ u in 𝓝 (0 : D.Harmonic), act (0,P.sectionMap u) = P.sectionMap u)
    (action_derivative : HasFDerivAt (fun ξ => act (ξ,x.val))
      (e.toContinuousLinearMap.comp D.gauge) 0)
    {v : E} (cocycle : D.residual (e.symm v) = 0) :
    ∃ (a : OrbitTangentRepresentative (G := Q) x v) (h : D.Harmonic),
      Subtype.val ∘ a.path.curve =ᶠ[𝓝 0] fun t : ℂ => P.sectionMap (t • h) := by
  obtain ⟨ξ,h,eq⟩ := D.exists_harmonic_gauge_of_residual_eq_zero cocycle
  have decomposition : v = e (D.gauge ξ) + e (D.harmonicInclusion h) := by
    simpa only [e.apply_symm_apply,map_add] using congrArg e eq
  obtain ⟨a,ha⟩ := OrbitTangentRepresentative.exists_ofSolutionProduct act group group_zero agrees P identity
    (e.toContinuousLinearMap.comp D.gauge) action_derivative ξ h decomposition
  exact ⟨a,h,ha⟩

/-- If the implicit slice is constructed in a fixed fiber, the
curve used for verticality in the Higgs bracket theorem stays over
that same base point. -/
theorem OrbitTangentRepresentative.exists_ofHilbertCocycle_fixedBase
    {Q S : Type*} [Group Q] {solution : E → Prop} [MulAction Q (Subtype solution)]
    {n : WithTop ℕ∞} (x : Subtype solution) (e : V ≃L[ℂ] E)
    (act : L × E → E) (group : L → Q) (group_zero : group 0 = 1)
    (agrees : (fun ξ => act (ξ,x.val)) =ᶠ[𝓝 (0 : L)] fun ξ => (group ξ • x).val)
    (P : SolutionProduct n act solution x.val
      (e.toContinuousLinearMap.comp D.harmonicInclusion))
    (identity : ∀ᶠ u in 𝓝 (0 : D.Harmonic), act (0,P.sectionMap u) = P.sectionMap u)
    (action_derivative : HasFDerivAt (fun ξ => act (ξ,x.val))
      (e.toContinuousLinearMap.comp D.gauge) 0)
    (base : MulAction.orbitRel.Quotient Q (Subtype solution) → S)
    (p : E → S) (projects : ∀ z : Subtype solution, base (orbitMk (G := Q) z) = p z.val)
    (fixed : p ∘ P.sectionMap =ᶠ[𝓝 (0 : D.Harmonic)] fun _ => p x.val)
    {v : E} (cocycle : D.residual (e.symm v) = 0) :
    ∃ a : OrbitTangentRepresentative (G := Q) x v,
      (base ∘ orbitMk (G := Q) ∘ a.path.curve) =ᶠ[𝓝 (0 : ℂ)] fun _ => base (orbitMk (G := Q) x) := by
  obtain ⟨a,h,ha⟩ := OrbitTangentRepresentative.exists_ofHilbertCocycle D x e act group
    group_zero agrees P identity action_derivative cocycle
  have hline : Tendsto (fun t : ℂ => t • h) (𝓝 (0 : ℂ)) (𝓝 (0 : D.Harmonic)) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, zero_smul] using!
      (ContinuousLinearMap.toSpanSingleton ℂ h).continuous.continuousAt (x := 0).tendsto
  refine ⟨a,?_⟩
  filter_upwards [ha,hline.eventually fixed] with t ht hf
  change base (orbitMk (G := Q) (a.path.curve t)) = base (orbitMk (G := Q) x)
  rw [projects,projects,show (a.path.curve t).val = P.sectionMap (t • h) from ht]
  exact hf

end Hilbert

end NonlinearHodge.PaperGeometry.HitchinSlice
