import ComplexFiberBundle.Geometry.KahlerFibrations.FiberDifferential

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
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace FiberCalculus

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] {X : ComplexManifold.{0}} {n : ℕ} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (Coord n) Y] {U : Set B} {V : Set X.carrier}

local notation "Z" => Coord n
local notation "M" => X.model

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℂ B] in
theorem slice (j : B → Y → X.carrier) (s : B) (y : Y)
    (hj : ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,M) ∞ (Function.uncurry j) (s,y)) :
    MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,M) (fun t => j t y) s := by
  have hi : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (@id B) s := mdifferentiableAt_id
  have hc : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,Z) (fun _ : B => y) s := mdifferentiableAt_const
  exact (hj.mdifferentiableAt (by simp)).comp s (hi.prodMk hc)

/-- The fiber differential is injective and the base Cauchy–Riemann defect
is in its image. Both statements follow by differentiating the two local
product identities, one on the fiber and one on the total space. -/
theorem vertical (oU : IsOpen U) (oV : IsOpen V) (f : X.carrier → B) (j : B → Y → X.carrier) (r : X.carrier → Y)
    (hf : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ,M) 𝓘(ℂ,B) f x)
    (hj : ∀ t ∈ U, ∀ y, ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,M) ∞
      (Function.uncurry j) (t,y))
    (hhol : ∀ t ∈ U, MDifferentiable 𝓘(ℂ,Z) 𝓘(ℂ,M) (j t))
    (hr : ∀ x ∈ V, MDifferentiableAt 𝓘(ℝ,M) 𝓘(ℝ,Z) r x)
    (hfJ : ∀ t ∈ U, ∀ y, f (j t y) = t)
    (hrJ : ∀ t ∈ U, ∀ y, r (j t y) = y)
    (hjR : ∀ x ∈ V, j (f x) (r x) = x)
    (hJV : ∀ s ∈ U, ∀ y, j s y ∈ V)
    (s : B) (hs : s ∈ U) (u : B) (y : Y) :
    Function.Injective (tangentD ℂ Z M (j s) y) ∧
    ∃ v : Z, tangentD ℝ B M (fun t => j t y) s (Complex.I • u) -
      Complex.I • tangentD ℝ B M (fun t => j t y) s u = tangentD ℝ Z M (j s) y v := by
  have hy := hJV s hs y
  have dr := hr (j s y) hy
  have dj := hhol s hs y
  obtain ⟨djR,ej⟩ := realTangent dj
  constructor
  · have he : r ∘ j s =ᶠ[𝓝 y] id := Eventually.of_forall (hrJ s hs)
    have inv (v : Z) : tangentD ℝ M Z r (j s y) (tangentD ℂ Z M (j s) y v) = v := by
      have eq := Axes.chain (g := r) (f := j s) dr djR v
      rw [Axes.germ he,Axes.dId,ej] at eq
      exact eq
    exact Function.LeftInverse.injective inv
  let x := j s y
  let a := fun t => j t y
  let d := tangentD ℝ B M a s (Complex.I • u) - Complex.I • tangentD ℝ B M a s u
  have df := hf x hy
  obtain ⟨dfR,ef⟩ := realTangent df
  have da := slice j s y (hj s hs y)
  have h0 : tangentD ℝ M B f x d = 0 := by
    have he : f ∘ a =ᶠ[𝓝 s] id := by
      filter_upwards [oU.mem_nhds hs] with t ht
      exact hfJ t ht y
    have hd (v : B) : tangentD ℂ M B f x (tangentD ℝ B M a s v) = v := by
      have eq := Axes.chain (g := f) (f := a) dfR da v
      rw [Axes.germ he,Axes.dId] at eq
      rw [← show x = a s from rfl,ef] at eq
      exact eq
    rw [ef]
    change tangentD ℂ M B f x d = 0
    unfold d
    rw [map_sub,map_smul (tangentD ℂ M B f x),hd,hd,sub_self]
  let v := tangentD ℝ M Z r x d
  refine ⟨v,?_⟩
  have h₁ : tangentD ℝ M M (fun z => j (f z) (r z)) x d =
      productD ℝ B Z M (Function.uncurry j) s y (0,v) := by
    have dh : MDifferentiableAt (𝓘(ℝ,B).prod 𝓘(ℝ,Z)) 𝓘(ℝ,M)
        (Function.uncurry j) (f x,r x) := (hj (f x) (by rw [show f x = s from hfJ s hs y]; exact hs) _).mdifferentiableAt (by simp)
    have hh : tangentD ℝ M M (fun z => j (f z) (r z)) x d =
        productD ℝ B Z M (Function.uncurry j) (f x) (r x) (tangentD ℝ M B f x d,v) := by
      have h := mfderiv_comp x dh (dfR.prodMk dr)
      rw [mfderiv_prodMk dfR dr] at h
      exact congrArg (fun T : M →L[ℝ] M => T d) h
    rw [hh,h0,show f x = s from hfJ s hs y,show r x = y from hrJ s hs y]
  have h₂ : tangentD ℝ Z M (j s) y v =
      productD ℝ B Z M (Function.uncurry j) s y (0,v) := by
    have hc : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,B) (fun _ : Y => s) y := mdifferentiableAt_const
    have hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,Z) (@id Y) y := mdifferentiableAt_id
    have h := (((hj s hs y).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      (hc.hasMFDerivAt.prodMk hi.hasMFDerivAt)).mfderiv
    simp only [mfderiv_id,mfderiv_const] at h
    exact congrArg (fun T : Z →L[ℝ] M => T v) h
  have eq : (fun z => j (f z) (r z)) =ᶠ[𝓝 x] id := by
    filter_upwards [oV.mem_nhds hy] with z hz
    exact hjR z hz
  rw [h₂,← h₁,Axes.germ eq,Axes.dId]

end FiberCalculus

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
