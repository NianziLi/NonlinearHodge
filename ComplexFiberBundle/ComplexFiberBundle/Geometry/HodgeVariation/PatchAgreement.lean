import ComplexFiberBundle.Geometry.HodgeVariation.ChosenPatchTransition
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
open OrbitDefect OrbitDefect.BundleTypes SmoothModel Isom
open OrbitDefect.Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

namespace Relative

section

variable {X₀ Y M : Type*} {r : Plots X₀} {r' : Plots Y}
    {C : GeometricChart r} {C' : GeometricChart r'}
    {a : C.D.Pts} {a' : C'.D.Pts}
    {p : X₀ → M} {q : Y → M}

/-- Coordinate agreement takes place in the global quotient, so the
two coordinate systems need not have the same ambient space. -/
def PatchAgreement (p : X₀ → M) (q : Y → M)
    (C : GeometricChart r) (C' : GeometricChart r')
    (a : C.D.Pts) (a' : C'.D.Pts) (F : Coord C.D.dim → Coord C'.D.dim) : Prop :=
  F a.val = a'.val ∧
  (∀ᶠ z in 𝓝 a.val, DifferentiableAt ℂ F z) ∧
  ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
    u.val = z ∧ u'.val = F z ∧ p (C.c u) = q (C'.c u')

variable {F : Coord C.D.dim → Coord C'.D.dim}
    {H : Coord C'.D.dim → Coord C.D.dim}

theorem PatchAgreement.left (hF : PatchAgreement p q C C' a a' F)
    (hH : PatchAgreement q p C' C a' a H) (hp : Function.Injective p) :
    id =ᶠ[𝓝 a.val] H ∘ F := by
  have hn : Tendsto F (𝓝 a.val) (𝓝 a'.val) := by
    rw [← hF.1]
    exact hF.2.1.self_of_nhds.continuousAt
  filter_upwards [hF.2.2,hn.eventually hH.2.2] with z hz hz'
  obtain ⟨u,v,hu,hv,h⟩ := hz
  obtain ⟨v',w,hv',hw,h'⟩ := hz'
  have e : v = v' := Subtype.ext (hv.trans hv'.symm)
  subst v'
  have e' := C.inj (hp (h.trans h'))
  exact hu.symm.trans ((congrArg Subtype.val e').trans hw)

theorem PatchAgreement.inverse_deriv (hF : PatchAgreement p q C C' a a' F)
    (hH : PatchAgreement q p C' C a' a H) (hp : Function.Injective p) :
    Function.LeftInverse (fderiv ℂ H a'.val) (fderiv ℂ F a.val) := by
  have hd := hH.2.1.self_of_nhds.hasFDerivAt
  rw [← hF.1] at hd
  have h := hd.comp a.val hF.2.1.self_of_nhds.hasFDerivAt
  rw [hF.1] at h
  have he := (h.congr_of_eventuallyEq (hF.left hH hp)).unique (hasFDerivAt_id _)
  exact fun v => DFunLike.congr_fun he v

def PatchAgreement.derivEquiv (hF : PatchAgreement p q C C' a a' F)
    (hH : PatchAgreement q p C' C a' a H)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    Coord C.D.dim ≃L[ℂ] Coord C'.D.dim :=
  ContinuousLinearEquiv.equivOfInverse (fderiv ℂ F a.val) (fderiv ℂ H a'.val)
    (hF.inverse_deriv hH hp) (hH.inverse_deriv hF hq)

end

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
