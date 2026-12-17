import ComplexFiberBundle.Geometry.HodgeVariation.OpenProjectiveSlices

noncomputable section
open Filter Topology Set
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {f : Y → S}
  (A : SmoothProjectiveCurves f)

variable (hn : ∀ t, Nonempty (CurveFiber f t))

namespace OpenFamily
variable {U : Set S} (oU : IsOpen U) (s t : ↥U)

theorem point_val (a : Slice (locus f (A.localChart s.val).e (A.localChart s.val).j))
    {w : Base (A.baseDimension s.val) × ℂ} (hw : realCoordinates w ∈ (slice A oU s a).U) :
    ((presentation A oU s hn).point (slice A oU s a) w).val = (A.localChart s.val).point a w :=
  decode_val A oU s hn (q := (w.1,a.g (realCoordinates w))) ((slice A oU s a).lands _ hw)

theorem compatible :
    (presentation A oU s hn).Compatible (presentation A oU t hn) := by
  have hc := A.compatible s.val t.val
  constructor
  · apply DifferentiableOn.congr (hc.1.mono ?_)
    · intro z hz
      change (A.localChart t.val).e ((chart A oU s).symm z).val = (A.localChart t.val).e ((A.localChart s.val).e.symm z)
      rw [chart_symm A oU s hz.1]
    · intro z hz
      refine ⟨hz.1.1,?_⟩
      rw [← chart_symm A oU s hz.1]
      exact hz.2
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    apply DifferentiableOn.congr ((hc.2 a ha b hb).mono ?_)
    · intro w hw
      change (A.localChart t.val).coordinates b ((presentation A oU s hn).point (slice A oU s a) w).val =
        (A.localChart t.val).coordinates b ((A.localChart s.val).point a w)
      rw [point_val A hn oU s a hw.1]
    · intro w hw
      refine ⟨hw.1.1,?_⟩
      rw [← point_val A hn oU s a hw.1]
      exact ⟨hw.2.1,hw.2.2.1.1,hw.2.2.2⟩

end OpenFamily

/-- Restriction of a smooth projective curve family to any open base set.
The original matrix embeddings and fiber coordinates are preserved. -/
def openFamily (U : Set S) (oU : IsOpen U) :
    SmoothProjectiveCurves (openProjection f U) where
  continuous := (A.continuous.comp continuous_subtype_val).subtype_mk _
  baseDimension s := A.baseDimension s.val
  projectiveDimension s := A.projectiveDimension s.val
  localChart s := OpenFamily.presentation A oU s hn
  compatible := OpenFamily.compatible A hn oU

theorem openFamily_dimension (U : Set S) (oU : IsOpen U) {d : ℕ}
    (hd : ∀ s ∈ U, A.baseDimension s = d) : ∀ s, (openFamily A hn U oU).baseDimension s = d :=
  fun s => hd s.val s.property

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
