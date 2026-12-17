import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonCharacterReading

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative

variable {A genus L} (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)




variable {Y : ∀ s, bundleLabels A genus L s ss → Type l}
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (RadialCoordinates.fiberCharts (c s) b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (h : ∀ s, (R s).center ss (c s) ≃ FiberSpace L (curveCoordinates A) s)
    (adjoint : Coord (LieCharts.ofComplex e L).dim → Coord (LieCharts.ofComplex e L).dim) (K : Subgroup G)

variable (hc : OnEachCurve ss R c h adjoint K)
    (hv : CharacterValues ss R c χ adjoint K)
    (hi : FiberInjective ss R c adjoint K)


include hc hv hi in
/-- A point of a local quotient and a point in the corresponding
central presentation represent isomorphic Higgs bundles if and
only if their actual flat classes agree. -/
theorem same_higgs (s : S) (z : (R s).dolbeault ss (c s))
    (x : (R z.2.1.val).center ss (c z.2.1.val)) :
    Represents ss R c s z x ↔ h z.2.1.val x =
      (R s).onCurve ss (c s) (χ s) (h s) z.2.1 ⟨z,rfl⟩ := by
  let y := (R s).onCurve ss (c s) (χ s) (h s) z.2.1 ⟨z,rfl⟩
  have hz := actual_reading ss R c χ h adjoint K hc hv s z
  rw [hc]
  constructor
  · intro he
    exact (Same.reads_iff he (flatValue y)).mp hz
  · exact hi s z x (flatValue y) hz

include hc hv hi in
theorem gauge_identification : Matched ss R c := by
  intro s z
  let y := (R s).onCurve ss (c s) (χ s) (h s) z.2.1 ⟨z,rfl⟩
  refine ⟨(h z.2.1.val).symm y,?_,?_⟩
  · exact (same_higgs ss R c χ h adjoint K hc hv hi s z _).mpr
      ((h z.2.1.val).apply_symm_apply y)
  · intro x hx
    exact (h z.2.1.val).eq_symm_apply.mpr
      ((same_higgs ss R c χ h adjoint K hc hv hi s z x).mp hx)

def comparison : Dol ss R c ≃ DifferentialModuli.SmoothPart L (curveCoordinates A) :=
  (Equiv.sigmaCongrRight h).trans flatSigma.symm

theorem comparison_fiber (s : S) (x : (R s).center ss (c s)) :
    comparison ss R c h ⟨s,x⟩ = (h s x).val := rfl

theorem comparison_over (x : Dol ss R c) :
    (comparison ss R c h x).val.1 = x.1 := (h x.1 x.2).property

theorem comparison_inverse (s : S) (y : FiberSpace L (curveCoordinates A) s) :
    (comparison ss R c h).symm y.val = ⟨s,(h s).symm y⟩ := by
  apply (comparison ss R c h).injective
  rw [Equiv.apply_symm_apply,comparison_fiber,Equiv.apply_symm_apply]

include hc hv hi in
theorem comparison_open (m : Matched ss R c) (s : S) (z : (R s).dolbeault ss (c s)) :
    comparison ss R c h (includePoint ss R c m s z) = ((R s).comparison ss (c s) (χ s) (h s) z).val :=
  congrArg Subtype.val ((same_higgs ss R c χ h adjoint K hc hv hi s z _).mp
    (includePoint_spec ss R c m s z))

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
