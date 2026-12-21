import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedLineFrame

/-!
# A closed representative of the polarization on an associated family

The hypotheses are local reduction frames, their isometric transitions
on the model fiber, and the linearization of the polarizing line in
these frames. No local horizontal curvature or global metric is prescribed.
The model Kähler form can be arbitrary in its polarization class.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized

open Filter Coupling.Global Subfibrations
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {κ : Type*} {L : LineAtlas n Y κ} {om : Forms n Y}
    {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
    [IsScalarTower ℝ ℂ A] [TopologicalSpace X] [ChartedSpace A X]
    {Q : Bochner.Line.Atlas A X} {S : Type*} [TopologicalSpace S] {π : X → S}

local notation "E" => Coord n

/-- A smooth reduction together with the induced identifications of
the line over each fiber. Each local frame reads the chosen copy of
the fiber by a holomorphic isometry. -/
structure Reduction [BorelSpace Y] (π : X → S)
    (Q : Bochner.Line.Atlas A X) (L : LineAtlas n Y κ) (om : Forms n Y) where
  U : S → Set S
  opened : ∀ a, IsOpen (U a)
  center : ∀ a, a ∈ U a
  frame : ∀ a, LineFrame Q L (π ⁻¹' U a)
  embed : S → Y → X
  fiber : ∀ s y, π (embed s y) = s
  hol : ∀ s, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,A) (embed s)
  coords : ∀ s x, π x = s → embed s ((frame s).r x) = x
  overlap : ∀ a s, s ∈ U a → ∃ k : Bihol n Y, pull k om = om ∧
    ∀ y, (frame a).r (embed s y) = k.e y
  linearized : ∀ a s, s ∈ U a → ∀ i j y,
    embed s y ∈ Q.U i → (frame a).r (embed s y) ∈ L.U j →
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ((frame a).scalar i j ∘ embed s) y

namespace Reduction

variable [BorelSpace Y] (R : Reduction π Q L om)

/-- Equality of forms on every model parametrization of every fiber. -/
def Restricts (Ω : TwoForm A X) : Prop :=
  ∀ s (c : Patch n Y) z, z ∈ c.dom → ∀ v w,
    let p := R.embed s ∘ c.param
    val Ω (p z) ![D E A p z v,D E A p z w] = om c z v w

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [FiniteDimensional ℂ A]
    [IsManifold 𝓘(ℂ,A) 1 X]

omit [FiniteDimensional ℂ A] [IsManifold 𝓘(ℂ,A) 1 X] in
private theorem scalar_hol {s a : S} (hs : s ∈ R.U a) {i : X} {j : κ}
    {c : Patch n Y} {z : Coord n} (hz : z ∈ c.dom)
    (hi : R.embed s (c.param z) ∈ Q.U i)
    (hj : (R.frame a).r (R.embed s (c.param z)) ∈ L.U j) :
    ContDiffAt ℂ ∞ ((R.frame a).scalar i j ∘ R.embed s ∘ c.param) z := by
  let r := (R.frame a).r
  have hcont : Continuous (r ∘ R.embed s) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have h : R.embed s y ∈ π ⁻¹' R.U a := by rw [Set.mem_preimage,R.fiber]; exact hs
    exact ((R.frame a).smooth _ h).continuousAt.comp ((R.hol s y).continuousAt)
  let U := (R.embed s ⁻¹' Q.U i) ∩ ((r ∘ R.embed s) ⁻¹' L.U j)
  have hu : IsOpen U := ((Q.opened i).preimage (R.hol s).continuous).inter
    ((L.isOpen j).preimage hcont)
  have hh : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ)
      ((R.frame a).scalar i j ∘ R.embed s) U :=
    fun y hy => (R.linearized a s hs i j y hy.1 hy.2).mdifferentiableWithinAt
  have hc : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,E) c.param c.dom :=
    fun y hy => (c.hol _ hy).mdifferentiableWithinAt
  exact contMDiffAt_iff_contDiffAt.mp (((holomorphic_smoothOn hu hh).contMDiffAt
    (hu.mem_nhds (show c.param z ∈ U from ⟨hi,hj⟩))).comp z
      ((holomorphic_smoothOn c.openDom hc).contMDiffAt (c.openDom.mem_nhds hz)))

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (hπ : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ π)
    (ρ : SmoothPartitionOfUnity S 𝓘(ℝ,B) S Set.univ) (hρ : ρ.IsSubordinate R.U)
    {f : κ → Y → ℝ} (hf : Metric L f)

def metric : Bochner.Line.Atlas A X :=
  Weight.glued (fun a => (R.frame a).weight ((R.opened a).preimage hπ.continuous) hf)
    ρ hρ hπ

theorem restricts (he : ChernEquals L om f) : R.Restricts (R.metric hπ ρ hρ hf).c₁ := by
  intro s c z hz v w
  let p := R.embed s ∘ c.param
  have hc : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,E) c.param c.dom :=
    fun y hy => (c.hol _ hy).mdifferentiableWithinAt
  have hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,A) ∞ p z := (holomorphic_smooth (R.hol s) _).comp z
    ((holomorphic_smoothOn c.openDom hc).contMDiffAt (c.openDom.mem_nhds hz))
  have h : ∀ᶠ y in 𝓝 z, π (p y) = s := Filter.Eventually.of_forall (fun _ => R.fiber _ _)
  apply Weight.vertical _ ρ hρ hπ hp h
  intro a ha
  obtain ⟨k,hk,hr⟩ := R.overlap a s ha
  exact (R.frame a).vertical hf he ((R.opened a).preimage hπ.continuous) hz hp.continuousAt
    (show π (p z) ∈ R.U a by rw [h.self_of_nhds]; exact ha) k hk
    (Filter.Eventually.of_forall (fun y => hr (c.param y)))
    (fun _ _ hi hj => R.scalar_hol ha hz hi hj) v w

variable [T2Space S] [SigmaCompactSpace S] [FiniteDimensional ℝ B]
    [IsManifold 𝓘(ℝ,B) ∞ S] [T2Space Y] [CompactSpace Y]

include hπ in
/-- The associated family admits a closed (1,1)-form in the
polarization class restricting to the given Kähler metric. -/
theorem exists_extension (ho : Kahler om) (hL : InChernClass L om) :
    ∃ Ω : TwoForm A X, SmoothTwo Ω ∧ ClosedTwo Ω ∧ TypeEleven (Bochner.baseComplex A X) Ω ∧
      Bochner.ExactTwo (Ω - Q.c₁) ∧ R.Restricts Ω := by
  obtain ⟨g,hg,he⟩ := chern_metric ho hL
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,B)
    isClosed_univ R.U R.opened (fun s _ => Set.mem_iUnion.mpr ⟨s,R.center s⟩)
  let K := R.metric hπ χ hχ hg
  exact ⟨K.c₁,K.smooth_c₁,K.closed_c₁,K.type_c₁,K.c₁_metric_exact Q rfl rfl,
    R.restricts hπ χ hχ hg he⟩

end Reduction
end NonlinearBKNMorphism.Polarized
