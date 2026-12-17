import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseGradient

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

local notation "E" => Coord n

open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}

variable [ConnectedSpace Y]

/-- At a Hamiltonian maximum the field vanishes. Holomorphic one-forms
take constant values on the field, hence vanish on the whole manifold. -/
theorem vanishing_of_hamiltonian (ho : Kahler om) {Z : holFields E Y}
    (hZ : Hamiltonian om Z) : KillsOneForms (patchField Z) := by
  obtain ⟨F,hF⟩ := compactHolomorphicFlow Z
  rw [← hF]
  obtain ⟨f,hf,he⟩ := hZ
  intro α hα
  obtain ⟨a,ha⟩ := evaluation_constant F hα
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.1.continuousOn
  obtain ⟨c,z,hz,rfl⟩ := patchCover (n := n) y
  have hm : IsLocalMax (f ∘ c.param) z :=
    Eventually.of_forall fun w => hy (mem_univ (c.param w))
  have hzero : F.W c z = 0 := by
    apply (kahler_invertible ho c hz).injective
    rw [map_zero,hF,← he c z hz,hm.fderiv_eq_zero]
  have e := ha c z hz
  rw [hzero,map_zero] at e
  exact fun d w hw => (ha d w hw).trans e.symm

omit [ConnectedSpace Y] in
theorem subtract_gradient (ho : Kahler om) (X Z : holFields E Y)
    (he : ∀ c z, z ∈ c.dom → ∀ v w,
        localExterior (fun t => om c t (patchField Z c t)) z v w =
        localExterior (fun t => om c t (patchField X c t)) z v w) :
    ClosedOne (fun c z => om c z (patchField (X - Z) c z)) := by
  obtain ⟨FX,hX⟩ := compactHolomorphicFlow X
  obtain ⟨FZ,hZ⟩ := compactHolomorphicFlow Z
  have dX := smooth_insertion ho FX
  have dZ := smooth_insertion ho FZ
  rw [hX] at dX
  rw [hZ] at dZ
  intro c z hz v w
  have hd := ((dX.1 c (allPatchesSmooth c) z hz).differentiableAt (by simp)).hasFDerivAt
  have hd' := ((dZ.1 c (allPatchesSmooth c) z hz).differentiableAt (by simp)).hasFDerivAt
  have q : (fun t => om c t (patchField (X - Z) c t)) =
      fun t => om c t (patchField X c t) - om c t (patchField Z c t) := by
    funext t
    rw [← map_sub]
    apply congrArg (om c t)
    unfold patchField
    exact map_sub _ _ _
  have hh := he c z hz v w
  change localExterior (fun t => om c t (patchField (X - Z) c t)) z v w = 0
  rw [q,localExterior]
  have d : fderiv ℝ (fun t => om c t (patchField X c t) - om c t (patchField Z c t)) z =
      fderiv ℝ (fun t => om c t (patchField X c t)) z -
      fderiv ℝ (fun t => om c t (patchField Z c t)) z := (hd.fun_sub hd').fderiv
  rw [d]
  simp only [localExterior,altJet_apply,sub_apply] at hh ⊢
  linarith

/-- The real part and the imaginary part of every holomorphic vector
field in the infinitesimal Albanese kernel are Hamiltonian. -/
theorem split_albanese (ho : Kahler om)
    (hc : ∃ r : ℝ, ∀ c : Patch n Y, ∀ z ∈ c.dom, scalar (om c) z = r)
    (X : holFields E Y) (hX : KillsOneForms (patchField X)) :
    ∃ U V : hamiltonians om, U.val + Complex.I • V.val = X := by
  obtain ⟨F,hF⟩ := compactHolomorphicFlow X
  obtain ⟨Z,f,hf,hg,he⟩ := holomorphic_gradient ho hc F
  rw [hF] at he
  let V := (-Complex.I) • Z
  have hv : Hamiltonian om V := by
    refine ⟨f,hf,?_⟩
    intro c z hz
    apply ContinuousLinearMap.ext
    intro v
    have h := ((ho.1 c).2.2 z hz).2.1 (patchField Z c z) (Complex.I • v)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at h
    dsimp only [V]
    rw [patch_csmul,neg_smul,map_neg,neg_apply,← hg c z hz v,← h]
  have hZ : KillsOneForms (patchField Z) := by
    have ev : Complex.I • V = Z := by
      unfold V
      rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
    intro α hα c z hz
    rw [← ev,patch_csmul,map_smul,vanishing_of_hamiltonian ho hv α hα c z hz,smul_zero]
  have hu : KillsOneForms (patchField (X - Z)) := by
    intro α hα c z hz
    have e : patchField (X - Z) c z = patchField X c z - patchField Z c z := by
      unfold patchField
      exact map_sub _ _ _
    rw [e,map_sub,hX α hα c z hz,hZ α hα c z hz,sub_zero]
  have hs : SmoothCovectorField (fun c z => om c z (patchField (X - Z) c z)) := by
    obtain ⟨G,hG⟩ := compactHolomorphicFlow (X - Z)
    rw [← hG]
    exact smooth_insertion ho G
  have hU : Hamiltonian om (X - Z) := exactContraction ho hu hs (subtract_gradient ho X Z he)
  refine ⟨⟨X-Z,(mem_hamiltonians _).mpr hU⟩,⟨V,(mem_hamiltonians _).mpr hv⟩,?_⟩
  change X - Z + Complex.I • ((-Complex.I) • Z) = X
  rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,sub_add_cancel]

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
