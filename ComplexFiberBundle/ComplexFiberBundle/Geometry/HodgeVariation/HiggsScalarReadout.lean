import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarTotal
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonReadGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  {H : Charts G Z η} {k : η} {c : κ → OpenPartialHomeomorph S ℂ}
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}


variable {a : ℂ} (ha : a ≠ 0)

theorem marked_scalar {T : Type*} [TopologicalSpace T] (m : T ≃ₜ S)
    (x : stableClasses (markedPullbackAtlas m A) (markedCurveCharts m c) H k M) :
    (markedClassEquiv m A c H k M).symm (scaleClass ha x) =
      scaleClass ha ((markedClassEquiv m A c H k M).symm x) :=
  Quot.inductionOn x fun _ => rfl

theorem marked_scalar_reading {T : Type*} [TopologicalSpace T] (m : T ≃ₜ S)
    (x : stableClasses (markedPullbackAtlas m A) (markedCurveCharts m c) H k M)
    {adjoint : Z → Z} {K : Subgroup G} {L : LieCharts G} (q : FlatClass L S) :
    reads adjoint K L (scaleClass ha x) (pullClass L m q) ↔
      reads adjoint K L (scaleClass ha ((markedClassEquiv m A c H k M).symm x)) q := by
  rw [read_marked,marked_scalar]

section
variable {B Δ : Type*} [TopologicalSpace B] {X : B → Type*} {V : Δ → B → Type*}
    [∀ b, TopologicalSpace (X b)] [∀ d b, TopologicalSpace (V d b)]
    (A : ∀ d b, Atlas (V d b) E (X b) G ι)
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ) (H : Charts G Z η) (k : η)

def scaleAt (ha : a ≠ 0) (b : B) : Marked.AtBase A c H k b ≃ Marked.AtBase A c H k b :=
  Equiv.sigmaCongrRight fun d => scaleGood ha (ℂ × Z) (A d b) (c b) H k

theorem scaleAt_insert (b : B) (x : Marked.AtBase A c H k b) :
    scaleTotal A c H k ha (Marked.insert A c H k b x) =
      Marked.insert A c H k b (scaleAt A c H k ha b x) := rfl

theorem scaled_at_bihol (b : B) :
    (∀ D q, atPlots A c H k b D q →
      atPlots A c H k b D (fun t => scaleAt A c H k ha b (q t))) ∧
    (∀ D q, atPlots A c H k b D q →
      atPlots A c H k b D (fun t => (scaleAt A c H k ha b).symm (q t))) :=
  sumPlots.equiv (fun d => scaleGood ha (ℂ × Z) (A d b) (c b) H k)
    (fun _ => (scaled_fiber_bihol ha).1) (fun _ => (scaled_fiber_bihol ha).2)

theorem rescaled_readout {Y : Type*} {L : LieCharts G} {K : Subgroup G} {adjoint : Z → Z}
    (b : B) (q : Y → FlatClass L (X b)) (f : Marked.AtBase A c H k b ≃ Y)
    (hf : ∀ x y, f x = y ↔ reads adjoint K L x.2.val.val (q y)) :
    ∀ x y, ((scaleAt A c H k ha b).trans f) x = y ↔
      reads adjoint K L (scaleClass ha x.2.val.val) (q y) :=
  fun x => hf (scaleAt A c H k ha b x)

end

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
