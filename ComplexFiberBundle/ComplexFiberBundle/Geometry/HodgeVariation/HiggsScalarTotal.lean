import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarFamilies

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

section
variable {B : Type*} [TopologicalSpace B] {X V : B → Type*}
    [∀ b, TopologicalSpace (X b)] [∀ b, TopologicalSpace (V b)]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    (A : ∀ b, Atlas (V b) E (X b) G ι)
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ) (H : Charts G Z η) (k : η)

def scaleBranch (ha : a ≠ 0) :
    Marked.SmoothPart M A c H k ≃ Marked.SmoothPart M A c H k :=
  Equiv.sigmaCongrRight fun b => scaleGood ha M (A b) (c b) H k

theorem scaled_branch_hol (N : ComplexBase B) :
    ∀ D q, smoothPlots M A c H k N D q →
      smoothPlots M A c H k N D (fun t => scaleBranch M A c H k ha (q t)) := by
  let f : Marked.Space M A c H k → Marked.Space M A c H k :=
    fun z => ⟨z.1,scaleFiber ha M (A z.1) (c z.1) H k z.2⟩
  have hf : QuotientHol (families M A c H k N) (families M A c H k N) f := by
    apply quotientHol_of_families
    intro D q hq
    exact ⟨hq.1,scaled_representatives (D := D) ha (q := fun t => (q t).2.val) hq.2⟩
  intro D q hq
  exact hf.2.2 D (fun t => inclusion M A c H k (q t)) hq

end

section
variable {B Δ : Type*} [TopologicalSpace B] {X : B → Type*} {V : Δ → B → Type*}
    [∀ b, TopologicalSpace (X b)] [∀ d b, TopologicalSpace (V d b)]
    (A : ∀ d b, Atlas (V d b) E (X b) G ι)
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ) (H : Charts G Z η) (k : η)

def scaleTotal (ha : a ≠ 0) : Marked.Total A c H k ≃ Marked.Total A c H k :=
  Equiv.sigmaCongrRight fun d => scaleBranch (ℂ × Z) (A d) c H k ha

theorem scaled_total (N : ComplexBase B) :
    (∀ D q, totalPlots A c H k N D q →
      totalPlots A c H k N D (fun t => scaleTotal A c H k ha (q t))) ∧
    (∀ D q, totalPlots A c H k N D q →
      totalPlots A c H k N D (fun t => (scaleTotal A c H k ha).symm (q t))) ∧
    ∀ z, (scaleTotal A c H k ha z).1 = z.1 ∧ (scaleTotal A c H k ha z).2.1 = z.2.1 ∧
      (scaleTotal A c H k ha z).2.2.val.val = scaleClass ha z.2.2.val.val := by
  refine ⟨?_,?_,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · intro D q hq
    exact sumPlots.map (fun d => scaleBranch (ℂ × Z) (A d) c H k ha)
      (fun d => scaled_branch_hol ha (ℂ × Z) (A d) c H k N) hq
  · intro D q hq
    exact sumPlots.map (fun d => scaleBranch (ℂ × Z) (A d) c H k (inv_ne_zero ha))
      (fun d => scaled_branch_hol (inv_ne_zero ha) (ℂ × Z) (A d) c H k N) hq
end

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
