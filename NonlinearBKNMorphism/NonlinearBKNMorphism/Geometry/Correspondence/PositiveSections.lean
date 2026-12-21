import NonlinearBKNMorphism.Geometry.Correspondence.FanoDensityAll
import NonlinearBKNMorphism.Geometry.Correspondence.InvariantDensity
import NonlinearBKNMorphism.Geometry.Linearization.FanoSectionBundles

/-!
# Flat and Higgs sections on a fiber with positive anticanonical line

The initial determinant metric need not be invariant. The Kähler-type
representation supplies a compact real form over which we average the
density. The same reduction gives the section criterion and both
linearizations for every choice of local sheets.
-/

noncomputable section
namespace NonlinearBKNMorphism.Rechart


open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Graphs.Suspension.PathCover RicciVolume
open ComplexFiberBundle.Geometry.HarmonicMetrics
open Bochner Sections
open scoped Manifold ContDiff Topology

attribute [local instance] structureAction tensorAction
attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel nonemptyStandard
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 320000


attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{0}} (L : ReductiveOfKahlerType K)

/-- The anticanonical metric has local weight equal to the determinant
of the Kähler metric times the exponential of a smooth real function.
Its Chern form is a positive multiple of the Kähler form. -/
def PositiveAnticanonical : Prop :=
  ∃ (g : SuspendedMetric.Tensor L.Y) (w : L.Y.carrier → ℝ) (l : ℝ),
    SuspendedMetric.Kahler L.Y g ∧ ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w ∧
      0 < l ∧ PositiveDensity L g w (standardFrame L) l

variable [Nonempty L.Y.carrier] [CompactSpace L.Y.carrier]
    {κ : SuspendedMetric.Tensor K.S} (hk : SuspendedMetric.Kahler K.S κ)

/-- Theorem 1.5 in the positive anticanonical metric formulation. -/
theorem positive_sections (h : PositiveAnticanonical L) :
    let b := euclidean L
    ∃ (M : MatrixMetric L) (ha : (matrix L b M).HasAction),
      let Z := (matrix L b M).matched ha ⟨hk.realForm,hk.realForm_isKahler⟩
      M.group = (matrixMetric L).group ∧
      IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
      (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
      ∀ A : HiggsGerms.Sheets K,
        Z.splitting.LinearizedSections hk.hermitian_form (hilbert L) (Z.realization A) := by
  obtain ⟨g,w,l,hg,hw,hl,hp⟩ := h
  let m := matrixMetric L
  obtain ⟨f,u,hf,hi,hu,hu',he⟩ := m.exists_invariant_density hg hw (standardFrame L) hp
  let M := m.fromDensity hf hi u hu hu' (standardFrame L) hl he
  have hi' := m.fromDensity_invariant hf hi u hu hu' (standardFrame L) hl he
  let ha := euclidean_action M u hu hi' hl he
  let Z := (matrix L (euclidean L) M).matched ha ⟨hk.realForm,hk.realForm_isKahler⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fano_density_all m hk hf hi u hu hu' hl he
  exact ⟨M,ha,m.stabilizer_of_density hf hi u hu hu' (standardFrame L) hl he,h₁,h₂,h₃,
    fun A => Z.splitting.linearized_sections hk.hermitian_form (hilbert L)
      (Z.realization A) (h₄ A)⟩

end NonlinearBKNMorphism.Rechart
