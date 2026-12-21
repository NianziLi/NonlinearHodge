import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedExtension

/-!
# Relative metric ratios in arbitrary reduction frames

A prescribed lift of an isometry need not preserve the chosen frame
norm exactly. On each component its logarithmic error is constant.
Consequently logarithmic differences along the fiber in a reduction
frame agree for all local metrics and their partition average.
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


namespace Reduction

variable [BorelSpace Y] (R : Reduction π Q L om)
    {G : Type*} {V : Set G} {χ : G → Y} {i : X} {j : κ} {q : G → X} {a : G → ℂ}

/-- A local frame in the reduction, expressed through its transition
to each of the frames used for gluing. The same transition acts on
the model fiber and by a holomorphic lift on its polarizing line. -/
structure InFrame (s : S) (i : X) (j : κ) (χ : G → Y) (V : Set G) (q : G → X)
    (a : G → ℂ) : Prop where
  base : ∀ y ∈ V, π (q y) = s
  model : ∀ y ∈ V, χ y ∈ L.U j
  total : ∀ y ∈ V, q y ∈ Q.U i
  nonzero : ∀ y ∈ V, a y ≠ 0
  transition : ∀ b, s ∈ R.U b → ∃ (k : Bihol n Y) (M : κ → κ → Y → ℂ),
    pull k om = om ∧ HolLift L k M ∧
    ∀ y ∈ V, (R.frame b).r (q y) = k.e (χ y) ∧
      ∀ l, k.e (χ y) ∈ L.U l → (R.frame b).scalar i l (q y) = M j l (χ y) * a y

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    {f : κ → Y → ℝ} (ho : Kahler om) (hf : Metric L f) (he : ChernEquals L om f)
    {s : S} (H : R.InFrame s i j χ V q a)

include ho hf he H in
theorem local_difference {b : S} (hb : s ∈ R.U b)
    {y z : G} (hy : y ∈ V) (hz : z ∈ V) (hc : χ y ∈ connectedComponent (χ z)) :
    (R.frame b).localWeight f i (q y) - (R.frame b).localWeight f i (q z) =
      (f j (χ y) - height (a y)) - (f j (χ z) - height (a z)) := by
  obtain ⟨k,M,hk,hM,ht⟩ := H.transition b hb
  obtain ⟨r,hr⟩ := global_defect hf hM
  have hd := (ComplexFiberBundle.Geometry.Mabuchi.ClassGeometry.kernelFromKahler
    om ho r (defect_smooth hf hM hr)).1.mp (defect_flat hf he hk hM hr)
  have hv (u : G) (hu : u ∈ V) :
      (R.frame b).localWeight f i (q u) = f j (χ u) - height (a u) + r (χ u) := by
    obtain ⟨l,hl⟩ := L.cover (k.e (χ u))
    have hu' : q u ∈ π ⁻¹' R.U b := by rw [Set.mem_preimage,H.base _ hu]; exact hb
    have hl' : (R.frame b).r (q u) ∈ L.U l := by rw [(ht u hu).1]; exact hl
    rw [(R.frame b).read_weight hf hu' (H.total _ hu) hl',(ht u hu).1,(ht u hu).2 _ hl,
      height_mul (hM.1 _ _ _ (H.model _ hu) hl) (H.nonzero _ hu),
      hr j l _ (H.model _ hu) hl,defect]
    ring
  rw [hv y hy,hv z hz,hd (χ z) (χ y) hc]
  ring

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (hπ : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ π)
    (ρ : SmoothPartitionOfUnity S 𝓘(ℝ,B) S Set.univ) (hρ : ρ.IsSubordinate R.U)

include ho he H in
theorem metric_difference {y z : G} (hy : y ∈ V) (hz : z ∈ V)
    (hc : χ y ∈ connectedComponent (χ z)) :
    ((R.metric hπ ρ hρ hf).logWeight i (q y) - Real.log (‖a y‖^2)) -
      ((R.metric hπ ρ hρ hf).logWeight i (q z) - Real.log (‖a z‖^2)) =
        -2 * Real.pi * (f j (χ y) - f j (χ z)) := by
  let W := fun b => (R.frame b).weight ((R.opened b).preimage hπ.continuous) hf
  let c := (f j (χ y) - height (a y)) - (f j (χ z) - height (a z))
  have hw : Weight.average W ρ i (q y) - Weight.average W ρ i (q z) = c := by
    unfold Weight.average
    rw [H.base y hy,H.base z hz,← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl (g := fun b => ρ b s * c) ?_).trans ?_
    · intro b hb
      have hm := hρ b ((ρ.mem_fintsupport_iff _ _).mp (ρ.finsupport_subset_fintsupport _ hb))
      rw [← mul_sub]
      exact congrArg ((ρ b s) * ·) (R.local_difference ho hf he H hm hy hz hc)
    · rw [← Finset.sum_mul,ρ.sum_finsupport s (Set.mem_univ _),one_mul]
  have hv (u : G) : (R.metric hπ ρ hρ hf).logWeight i (q u) =
      -2 * Real.pi * Weight.average W ρ i (q u) := Real.log_exp _
  rw [hv,hv,Real.log_pow,Real.log_pow,sub_right_comm]
  unfold c height at hw
  field_simp at hw
  push_cast
  linarith

end Reduction
end NonlinearBKNMorphism.Polarized
