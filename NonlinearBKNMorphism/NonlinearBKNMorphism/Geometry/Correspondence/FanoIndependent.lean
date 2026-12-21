import NonlinearBKNMorphism.Geometry.Correspondence.FanoCorrespondence

/-!
# Independent base metrics in the Fano section theorem

The invariant anticanonical density and the admissible identifications
are chosen once. For each harmonic reduction the degree criterion and
the Simpson correspondence then hold for every Kähler metric used to
compute degree. In particular the choice of base form used to construct
the matched Higgs bundle is independent of this metric.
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

variable [Nonempty L.Y.carrier] [CompactSpace L.Y.carrier]

/-- The metric chosen from the positive anticanonical line works for all
harmonic reductions and their smooth complex realizations. -/
theorem positive_simpson_all_reductions (h : PositiveAnticanonical L) :
    let b := euclidean L
    ∃ M : MatrixMetric L,
      (matrix L b M).HasAction ∧
      M.group = (matrixMetric L).group ∧
      IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
      (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
      ∀ (r : (matrix L b M).SmoothReduction) (hr : r.Harmonic)
        (X : Realization (r.splitting hr).reduction), X.Smooth →
        ∀ (κ : SuspendedMetric.Tensor K.S) (hk : SuspendedMetric.Kahler K.S κ),
          (r.splitting hr).SimpsonSections hk.hermitian_form (hilbert L) X := by
  obtain ⟨g,w,l,hg,hw,hl,hp⟩ := h
  let m := matrixMetric L
  obtain ⟨f,u,hf,hi,hu,hu',he⟩ := m.exists_invariant_density hg hw (standardFrame L) hp
  let M := m.fromDensity hf hi u hu hu' (standardFrame L) hl he
  have hi' := m.fromDensity_invariant hf hi u hu hu' (standardFrame L) hl he
  let b := euclidean L
  refine ⟨M,euclidean_action M u hu hi' hl he,
    m.stabilizer_of_density hf hi u hu hu' (standardFrame L) hl he,
    (admissible L b).1,(admissible L b).2,totalEquiv_projection L b,?_⟩
  intro r hr X hX κ hk
  apply (r.splitting hr).simpson_sections hk.hermitian_form (hilbert L) X
  exact (matrix L b M).fano_density_realized (hilbert L) r hr X hX hk (u ∘ back L.Y b)
    (correction_smooth L b u hu) (correction_invariant L b M u hi') hl
    (euclidean_density M u hu he)

/-- Theorem 1.5 with a single admissible recharting. Fix any matched pair
and any system of sheets before choosing the Kähler metric for degree. -/
theorem fano_simpson_sections_independent (h : AmpleAnticanonical L) :
    let b := euclidean L
    ∃ (M : MatrixMetric L) (ha : (matrix L b M).HasAction),
      M.group = (matrixMetric L).group ∧
      IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
      (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
      ∀ ω₀ : HiggsGerms.Form K.S,
        let Z := (matrix L b M).matched ha ω₀
        ∀ (A : HiggsGerms.Sheets K) (κ : SuspendedMetric.Tensor K.S)
          (hk : SuspendedMetric.Kahler K.S κ),
          Z.splitting.SimpsonSections hk.hermitian_form (hilbert L) (Z.realization A) := by
  obtain ⟨M,ha,hm,ht,hf,he,hs⟩ :=
    positive_simpson_all_reductions L (positive_of_ample L h)
  refine ⟨M,ha,hm,ht,hf,he,fun ω₀ => ?_⟩
  let Z := (matrix L (euclidean L) M).matched ha ω₀
  exact fun A => hs Z.r Z.harmonic (Z.realization A) (Z.smooth A)

end NonlinearBKNMorphism.Rechart
