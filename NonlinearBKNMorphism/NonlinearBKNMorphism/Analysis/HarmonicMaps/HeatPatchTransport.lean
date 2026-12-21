import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameNaturality
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchOverlap


noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open Metric
variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  {Γ : Type*} [Group Γ] [MulAction Γ D]
  {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}

/-- Geometric hypotheses for descending the pullback tangent bundle. -/
structure HeatDeck (π : D → S) (f : D → Y) (m : Y → Bil F) (L : Γ → Y → Y) : Prop where
  proj : IsLocalHomeomorph π
  invariant : ∀ γ : Γ, ∀ d : D, π (γ • d) = π d
  transitive : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f
  action : ∀ γ, HeatIsometry m (L γ)
  unit : ∀ y, L 1 y = y
  mul : ∀ a b y, L (a*b) y = L a (L b y)
  equivariant : ∀ γ x, f (γ • x) = L γ (f x)

variable (H : HeatDeck (E:=E) π f m L)

/-- On a fibre, the unique deck element carrying d to e. -/
def deckBetween (Γ : Type*) [Group Γ] [MulAction Γ D] (d e : D) : Γ :=
  Classical.epsilon (fun a : Γ => a • d = e)

omit [ChartedSpace E S] [IsManifold 𝓘(ℝ,F) ∞ Y] in
include H in
lemma HeatDeck.between {d e : D} (he : π e = π d) : deckBetween Γ d e • d = e :=
  Classical.epsilon_spec (H.transitive d e he).exists

omit [ChartedSpace E S] [IsManifold 𝓘(ℝ,F) ∞ Y] in
include H in
lemma HeatDeck.between_eq {d e : D} {γ : Γ} (he : e = γ • d) :
    deckBetween Γ d e = γ := by
  have hs : π e = π d := by rw [he,H.invariant]
  exact (H.transitive d e hs).unique (H.between hs) he.symm

namespace HeatPatch
variable (P Q R : HeatPatch E F π f)

/-- Linear transition from the P frame to the Q frame, with the
argument x in the P coordinates. -/
def transport (L : Γ → Y → Y) (x : E) : F →L[ℝ] F :=
  frameTransition (L (deckBetween Γ (P.lift x) (Q.lift (P.shift Q x)))) P.y Q.y (f (P.lift x))

omit [IsManifold 𝓘(ℝ,F) ∞ Y] in
lemma shift_sheet {x : E} (hx : x ∈ P.overlapSet Q) :
    π (Q.lift (P.shift Q x)) = π (P.lift x) :=
  (Q.sheet hx.2).trans (P.projects x (ball_subset_closedBall hx.1)).2.symm

omit [IsManifold 𝓘(ℝ,F) ∞ Y] in
include H in
lemma transport_eq {x : E} {γ : Γ} (he : Q.lift (P.shift Q x) = γ • P.lift x) :
    P.transport Q L x = frameTransition (L γ) P.y Q.y (f (P.lift x)) := by
  rw [transport,H.between_eq he]

include H in
theorem transport_smooth [ContinuousConstSMul Γ D] [IsManifold 𝓘(ℝ,E) ∞ D]
    {x : E} (hx : x ∈ P.overlapSet Q) :
    ContDiffAt ℝ ∞ (P.transport Q L) x := by
  obtain ⟨γ,hγ,-⟩ := P.overlap_local Q H.proj H.invariant H.transitive hx
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.lift x :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt E P.p).open_target.mem_nhds (P.inside (ball_subset_closedBall hx.1)))
  have ht : L γ (f (P.lift x)) ∈ (chartAt F Q.y).source := by
    rw [← H.equivariant,← hγ.self_of_nhds]
    exact Q.target _ (ball_subset_closedBall (P.shift_mem Q hx).1)
  apply (frameTransition_smooth (H.action γ).smooth ((H.smooth _).comp x hs)
    (P.target _ (ball_subset_closedBall hx.1)) ht).congr_of_eventuallyEq
  filter_upwards [hγ] with z hz using transport_eq H P Q hz

variable [FiniteDimensional ℝ F] [T2Space Y]
variable (C : GeodesicallyComplete m) (hn : NPC m)

include H hn in
lemma transport_exp {x : E} (hx : x ∈ P.overlapSet Q) {γ : Γ}
    (he : Q.lift (P.shift Q x) = γ • P.lift x) (w : F) :
    heatCoordinates C f Q.p Q.y (P.shift Q x,P.transport Q L x w) =
      L γ (heatCoordinates (E:=E) C f P.p P.y (x,w)) := by
  have ht : L γ (f (P.lift x)) ∈ (chartAt F Q.y).source := by
    rw [← H.equivariant,← he]
    exact Q.target _ (ball_subset_closedBall (P.shift_mem Q hx).1)
  change expInFrame C Q.y (f (Q.lift (P.shift Q x))) (P.transport Q L x w) =
    L γ (expInFrame C P.y (f (P.lift x)) w)
  rw [transport_eq H P Q he,he,H.equivariant]
  exact expInFrame_natural C hn (H.action γ) (P.target _ (ball_subset_closedBall hx.1)) ht w

variable [SimplyConnectedSpace Y]

include H C hn in
lemma transport_left {x : E} (hx : x ∈ P.overlapSet Q) (w : F) :
    Q.transport P L (P.shift Q x) (P.transport Q L x w) = w := by
  let γ := deckBetween Γ (P.lift x) (Q.lift (P.shift Q x))
  have he : Q.lift (P.shift Q x) = γ • P.lift x := (H.between (P.shift_sheet Q hx)).symm
  have hd : P.lift (Q.shift P (P.shift Q x)) = γ⁻¹ • Q.lift (P.shift Q x) := by
    rw [P.shift_left Q hx,he,inv_smul_smul]
  have e := transport_exp H Q P C hn (P.shift_mem Q hx) hd (P.transport Q L x w)
  rw [P.shift_left Q hx,transport_exp H P Q C hn hx he,← H.mul,inv_mul_cancel,H.unit] at e
  exact expInFrame_injective C hn (P.target _ (ball_subset_closedBall hx.1)) e

include H C hn in
lemma transport_invertible {x : E} (hx : x ∈ P.overlapSet Q) :
    (P.transport Q L x).IsInvertible := by
  let d := P.transport Q L x
  have h : Function.Injective d :=
    Function.LeftInverse.injective (transport_left H P Q C hn hx)
  have hk : d.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr h
  have hr : d.toLinearMap.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk)
  exact ⟨ContinuousLinearEquiv.ofBijective d hk hr,rfl⟩

include H C hn in
theorem transport_comp {x : E} (hq : x ∈ P.overlapSet Q) (hr : x ∈ P.overlapSet R)
    (w : F) :
    Q.transport R L (P.shift Q x) (P.transport Q L x w) = P.transport R L x w := by
  have hs : Q.shift R (P.shift Q x) = P.shift R x := by
    unfold shift
    rw [Q.base.left_inv hq.2.1]
  have ht : P.shift Q x ∈ Q.overlapSet R := Q.overlap_mem R hq.2 hr.2
  let γ := deckBetween Γ (P.lift x) (Q.lift (P.shift Q x))
  let δ := deckBetween Γ (Q.lift (P.shift Q x)) (R.lift (Q.shift R (P.shift Q x)))
  have he : Q.lift (P.shift Q x) = γ • P.lift x := (H.between (P.shift_sheet Q hq)).symm
  have hd : R.lift (Q.shift R (P.shift Q x)) = δ • Q.lift (P.shift Q x) :=
    (H.between (Q.shift_sheet R ht)).symm
  have hf : R.lift (P.shift R x) = (δ * γ) • P.lift x := by
    rw [mul_smul,← he,← hd,hs]
  have e := transport_exp H Q R C hn ht hd (P.transport Q L x w)
  rw [hs,transport_exp H P Q C hn hq he,← H.mul,← transport_exp H P R C hn hr hf] at e
  exact expInFrame_injective C hn (R.target _ (ball_subset_closedBall (P.shift_mem R hr).1)) e

end HeatPatch

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
