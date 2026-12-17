import ComplexFiberBundle.Geometry.KahlerFibrations.LiftVariation
import ComplexFiberBundle.Geometry.KahlerFibrations.FrameVelocity
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberDefect

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "Z" => Coord n
local notation "C" => complexFrame G

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] {X : ComplexManifold.{0}} {κ : Type*}
  {H : TotalLineAtlas X κ} {U : Set B} {j : B → Y → X.carrier}


variable [CompactSpace Y] [T2Space Y] {V : Set X.carrier}

open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open FiberCalculus

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [IsScalarTower ℝ ℂ B] in
theorem transition_defect {a : X.carrier → ℂ} {y : Y} {s u : B} {W : holFields Z Y}
    (ha : MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) a (j s y))
    (hj : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,X.model) (fun t => j t y) s)
    (hhol : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,X.model) (j s) y)
    (he : tangentD ℝ B X.model (fun t => j t y) s (Complex.I • u) -
      Complex.I • tangentD ℝ B X.model (fun t => j t y) s u =
        tangentD ℝ Z X.model (j s) y (W.val y)) :
    tangentD ℝ B ℂ (fun t => a (j t y)) s (Complex.I • u) -
      Complex.I * tangentD ℝ B ℂ (fun t => a (j t y)) s u =
        tangentD ℝ Z ℂ (a ∘ j s) y (W.val y) := by
  have hh := (realTangent ha).1
  have hxy := Axes.chain (g := a) (f := j s) hh (realTangent hhol).1 (W.val y)
  have eq := congrArg (tangentD ℝ X.model ℂ a (j s y)) he
  have hc (v : X.model) : tangentD ℝ X.model ℂ a (j s y) (Complex.I • v) =
      Complex.I * tangentD ℝ X.model ℂ a (j s y) v := by
    rw [(realTangent ha).2]
    exact map_smul (tangentD ℂ X.model ℂ a (j s y)) _ _
  rw [map_sub,hxy,hc,Axes.chain (g := a) (f := fun t => j t y) hh hj,
    Axes.chain (g := a) (f := fun t => j t y) hh hj] at eq
  exact eq

omit [BorelSpace Y] [IsScalarTower ℝ ℂ B] in
theorem HasLiftVariation.linearLift {s u : B} {W : holFields Z Y}
    (hm : FiberLift H L (j s))
    (hj : ∀ y, MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,X.model) (fun t => j t y) s)
    (hu : HasLiftVariation H L j s u) (hi : HasLiftVariation H L j s (Complex.I • u))
    (hw : ∀ y, tangentD ℝ B X.model (fun t => j t y) s (Complex.I • u) -
      Complex.I • tangentD ℝ B X.model (fun t => j t y) s u =
        tangentD ℝ Z X.model (j s) y (W.val y)) :
    ∃ b : ι → Y → ℂ, LinearLift L W b := by
  obtain ⟨hhol,m,hM⟩ := hm
  obtain ⟨p,hp,hp'⟩ := hu
  obtain ⟨q,hq,hq'⟩ := hi
  let r := fun i k y => q i k y - Complex.I * p i k y
  apply FrameVelocity.linearLift (r := r) hhol hM
  · intro i k y hi hk
    exact (hq i k y hi hk).sub (mdifferentiableAt_const.mul (hp i k y hi hk))
  · intro i k i' k' y hi hk hi' hk'
    have ht := transition_defect
      ((H.hol k k' _ hk hk').mdifferentiableAt (by simp)) (hj y) (hhol y) (hw y)
    change q i' k' y - Complex.I * p i' k' y - (q i k y - Complex.I * p i k y) = _
    rw [← ht,sub_div,mul_div_assoc]
    linear_combination hq' i k i' k' y hi hk hi' hk' - Complex.I * hp' i k i' k' y hi hk hi' hk'

/-- The failure of complex linearity in the base direction of a jointly
smooth product with logarithmic line variations is an infinitesimal
polarized automorphism of its model fiber. -/
theorem polarizedTangent (A : PolarizedAction L (complexFrame G))
    (oU : IsOpen U) (oV : IsOpen V) (f : X.carrier → B) (j : B → Y → X.carrier)
    (r : X.carrier → Y)
    (hf : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,B) f x)
    (hj : ∀ t ∈ U, ∀ y, ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞
      (Function.uncurry j) (t,y))
    (hhol : ∀ t ∈ U, MDifferentiable 𝓘(ℂ,Z) 𝓘(ℂ,X.model) (j t))
    (hr : ∀ x ∈ V, MDifferentiableAt 𝓘(ℝ,X.model) 𝓘(ℝ,Z) r x)
    (hfJ : ∀ t ∈ U, ∀ y, f (j t y) = t)
    (hrJ : ∀ t ∈ U, ∀ y, r (j t y) = y)
    (hjR : ∀ x ∈ V, j (f x) (r x) = x)
    (hJV : ∀ s ∈ U, ∀ y, j s y ∈ V)
    (hm : ∀ t ∈ U, FiberLift H L (j t))
    (s : B) (hs : s ∈ U) (hD : ∀ u : B, HasLiftVariation H L j s u) (u : B) :
    ∃ ξ : G.model, ∀ y : Y, tangentD ℝ B X.model (fun t => j t y) s (Complex.I • u) -
      Complex.I • tangentD ℝ B X.model (fun t => j t y) s u =
        tangentD ℝ Z X.model (j s) y (tangentD ℝ G.model Z (fun h => (A.act h).e y) 1 ξ) := by
  obtain ⟨W,hW⟩ := fiberDefect oU oV f j r hf hj hhol hr hfJ hrJ hjR hJV s hs u
  obtain ⟨b,hb⟩ := HasLiftVariation.linearLift (hm s hs)
    (fun y => slice j s y (hj s hs y)) (hD u) (hD (Complex.I • u)) hW
  obtain ⟨ξ,hξ⟩ := hb.tangent A
  refine ⟨ξ, fun y => ?_⟩
  rw [hξ,hW]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
