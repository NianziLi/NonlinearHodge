import NonlinearBKNMorphism.Geometry.Subbundles.OperatorStability
import NonlinearBKNMorphism.Geometry.Subbundles.OperatorCurvature

/-!
# The flat subbundle criterion in a vector bundle atlas

The compressed Chern form is read in the same frame as the adapted
matrix equations by invariance of the curvature trace. The harmonic
equations remain the ordinary unitary matrix equations. All tests on
the subbundle itself use the ambient operators on vectors.
-/

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace ComplexConjugate Matrix Matrix.Norms.Elementwise
open Filter Set Complex Matrix
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas

open Subbundles Subbundles.Adapted
open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B E G U Z : Type} {S ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {A : Atlas B S E ι} {m : ℕ} {D : ProjectiveData B S E ι m}

def FlatOn (j : G →ₗᵢ[ℂ] E) (L : A.Connection) (M : A.Higgs) : Prop :=
  ∀ i s, s ∈ A.baseSet i → ∀ v, Stable j (totalPart (L.form i s) (M.form i s) v)

def HiggsOn (j : G →ₗᵢ[ℂ] E) (L : A.Connection) (M : A.Higgs) : Prop :=
  ∀ i s, s ∈ A.baseSet i → ∀ v, Stable j (antiPart (L.form i s) v) ∧ Stable j (M.form i s v)

namespace ProjectiveData.Preserves

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {j : G →ₗᵢ[ℂ] E} (h : D.Preserves j)
    (e : OrthonormalBasis (U ⊕ Z) ℂ E) (d : OrthonormalBasis U ℂ G)
    (hj : ∀ u, j (d u) = e (.inl u)) (L : D.frames.Connection) (M : D.frames.Higgs)

local instance criterionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

def gauges : Gauges B S U Z :=
  adaptedGauges e L M D.unitary (aligned_of_preserves e d j D.unitary h hj)

local notation "H" => h.gauges e d hj L M

theorem centered_connection [FiniteDimensional ℂ G] (i : ι) (s : S) :
    (h.connection L).centered i s = Projective537.induced (L.centered i s) j := rfl

omit [FiniteDimensional ℂ B] in
private theorem firstChern_germ [FiniteDimensional ℂ G] (j : G →ₗᵢ[ℂ] E)
    {K R : Projective537.Gauge B E} (hg : K =ᶠ[𝓝 0] R) :
    Projective537.firstChern (Projective537.induced K j) 0 =
      Projective537.firstChern (Projective537.induced R j) 0 := by
  have he : Projective537.induced K j =ᶠ[𝓝 0] Projective537.induced R j := by
    filter_upwards [hg] with z hz
    rw [Projective537.induced,Projective537.induced,hz]
  funext a b
  simp only [Projective537.firstChern,Projective537.curvature,
    he.self_of_nhds,he.fderiv_eq (𝕜 := ℝ)]

variable (hl : L.Metric)
include hl

theorem flat_iff : (H).Flat ↔ FlatOn j L M := by
  have he (i : ι) (s : S) (hi : s ∈ D.frames.baseSet i) (v : B) :=
    stable_flat e d j hj (L.form i s) (M.form i s) (hl i s hi) (M.type10 i s hi) v
  exact ⟨fun hf i s hi v => ((he i s hi v).mp (hf i s hi v)).1,
    fun hf i s hi v => (he i s hi v).mpr ⟨hf i s hi v,hf i s hi (I • v)⟩⟩

theorem higgs_iff : (H).Higgs ↔ HiggsOn j L M := by
  have he (i : ι) (s : S) (hi : s ∈ D.frames.baseSet i) (v : B) :=
    stable_higgs e d j hj (L.form i s) (M.form i s) (hl i s hi) (M.type10 i s hi) v
  exact ⟨fun hg i s hi v => (he i s hi v).mp (hg i s hi v),
    fun hg i s hi v => (he i s hi v).mpr (hg i s hi v)⟩

variable [FiniteDimensional ℂ G]

set_option maxHeartbeats 400000 in
theorem chern_eq : (h.connection L).chernForm = (H).firstChern := by
  funext s
  let i := (H).atPoint s
  have hi : s ∈ h.atlas.baseSet i := (H).mem s
  have hg : (H).projectiveGauge e s =ᶠ[𝓝 0] L.centered i s :=
    connection_germ e L M D.unitary (aligned_of_preserves e d j D.unitary h hj) hl s
  rw [(h.connection L).chernForm_frame hi,h.centered_connection L i s,
    ← (H).firstChern_induced e d j hj s]
  exact (firstChern_germ j hg).symm

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]
    (η : Subfibrations.TwoForm B S) (hη : Subfibrations.Hermitian (baseComplex B S) η)

omit [CompactSpace S] [T2Space S] in
theorem degree_eq (hn : 0 < Module.finrank ℂ B) :
    wedgeDegree η hη (h.connection L).chernForm = (H).degree η hη := by
  rw [h.chern_eq e d hj L M hl,(H).degree_eq_wedge η hη hn]

omit [CompactSpace S] [T2Space S] in
theorem degree_nonpos (hn : 0 < Module.finrank ℂ B) (hh : (H).Harmonic)
    (hg : HiggsOn j L M) : wedgeDegree η hη (h.connection L).chernForm ≤ 0 := by
  rw [h.degree_eq e d hj L M hl η hη hn]
  exact (H).degree_nonpos η hη hh ((h.higgs_iff e d hj L M hl).mpr hg)

theorem flat_iff_zero (hn : 0 < Module.finrank ℂ B) (hh : (H).Harmonic)
    (hg : HiggsOn j L M) :
    FlatOn j L M ↔ wedgeDegree η hη (h.connection L).chernForm = 0 := by
  rw [h.degree_eq e d hj L M hl η hη hn,← h.flat_iff e d hj L M hl]
  exact (H).flat_iff_degree_zero η hη hh ((h.higgs_iff e d hj L M hl).mpr hg)

theorem flat_iff_higgs_zero (hn : 0 < Module.finrank ℂ B) (hd : Subfibrations.ClosedTwo η)
    (hh : (H).Harmonic) :
    FlatOn j L M ↔ HiggsOn j L M ∧ wedgeDegree η hη (h.connection L).chernForm = 0 := by
  rw [h.degree_eq e d hj L M hl η hη hn,← h.flat_iff e d hj L M hl,← h.higgs_iff e d hj L M hl]
  exact (H).flat_iff_higgs_and_degree_zero η hη hd hh

end ProjectiveData.Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas
