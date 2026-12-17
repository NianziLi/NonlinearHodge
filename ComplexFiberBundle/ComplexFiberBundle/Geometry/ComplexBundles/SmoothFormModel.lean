import ComplexFiberBundle.Geometry.ComplexBundles.SmoothHomModel

/-! # Smooth coefficient-valued one-forms in the adapted tangent frames -/

noncomputable section

open TopologicalSpace Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι}
  (k : Atlas (E := E) (B := B) f U V)

local notation "Ω" => TangentForms.Omega01 (E := E) (B := B) f
local notation "A" => B × Module.Dual ℂ V

/-- Evaluation of a form at a fixed chart direction and dual coefficient.
The zero extension outside the coordinate domain only specifies a total function. -/
def oneFormCoordinate (O : Opens X) (i : ι) (a : A) (v : B × V) :
    Raw Ω O →ₗ[ℂ] ((B × V) → ℂ) := by
  classical
  refine { toFun := fun r z => if h : (k.chart i).symm z ∈ O ∧ (k.chart i).symm z ∈ U.U i then
              k.frames.form i ⟨_,h.2⟩ a v (r ⟨_,h.1⟩) else 0
           map_add' := ?_
           map_smul' := ?_ }
  · intro r t
    funext z
    simp only [Pi.add_apply]
    split <;> simp
  · intro c r
    funext z
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

def SmoothOneFormOn (O : Opens X) (r : Raw Ω O) : Prop :=
  ∀ i (x : O), x.val ∈ U.U i → ∀ (a : A) (v : B × V),
    ContDiffAt ℝ ∞ (k.oneFormCoordinate O i a v r) (k.chart i x.val)

omit [NormedSpace ℝ B] [NormedSpace ℝ V] in
theorem oneFormCoordinate_restrict {O J : Opens X} (j : J ≤ O) (r : Raw Ω O)
    (i : ι) (x : J) (hi : x.val ∈ U.U i) (a : A) (v : B × V) :
    k.oneFormCoordinate J i a v (restrictFn j r) =ᶠ[𝓝 (k.chart i x.val)]
      k.oneFormCoordinate O i a v r := by
  classical
  filter_upwards [k.eventually_inverse_mem J i x.property hi,
    k.eventually_inverse_mem (U.U i) i hi hi] with z hz hu
  change (if h : _ ∈ J ∧ _ ∈ U.U i then _ else _) = (if h : _ ∈ O ∧ _ ∈ U.U i then _ else _)
  rw [dif_pos (And.intro hz hu)]
  split
  · rfl
  · exact (by rename_i hn; exact (hn ⟨j hz, hu⟩).elim)

def smoothOneForms : Forms Ω where
  regular O := {
    carrier := {r | k.SmoothOneFormOn O r}
    zero_mem' := by
      intro i x hi a v
      rw [map_zero]
      exact contDiffAt_const
    add_mem' := by
      intro r t hr ht i x hi a v
      rw [map_add]
      exact (hr i x hi a v).add (ht i x hi a v)
    smul_mem' := by
      intro c r hr i x hi a v
      rw [map_smul]
      exact (hr i x hi a v).const_smul c }
  restrict_mem := by
    intro O J j r hr i x hi a v
    exact (hr i ⟨x.val,j x.property⟩ hi a v).congr_of_eventuallyEq
      (k.oneFormCoordinate_restrict j r i x hi a v)

theorem smoothOne_local : AnalyticResolution.Local (X := TopCat.of X) k.smoothOneForms := by
  intro O r hr i x hi a v
  obtain ⟨J, hx, j, hJ⟩ := hr x
  exact (hJ i ⟨x.val,hx⟩ hi a v).congr_of_eventuallyEq
    (k.oneFormCoordinate_restrict j r i ⟨x.val,hx⟩ hi a v).symm

theorem smoothOne_coverLocal : GlobalDolbeault.LocalRegularity U k.smoothOneForms := by
  intro r hr
  apply k.smoothOne_local
  intro x
  obtain ⟨i, hi⟩ := U.covers x.val
  exact ⟨U.U i, hi, le_top, hr i⟩

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]

/-- Construct the adapted calculus using actual smooth sections in degrees
zero and one. The coordinate differential, its square-zero law and
holomorphic transition data are the remaining inputs. -/
def smoothChartCalculus (two : Forms (TangentForms.Omega02 (E := E) (B := B) f))
    (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) k.smoothHomForms)
      k.smoothOneForms two)
    (hinv : k.InverseHolomorphic)
    (trans : HolomorphicFrames.HolomorphicTransitions (E := E)
      (HolomorphicFrames.homFrames k.baseFrame k.totalFrame))
    (hs : ∀ O, k.holomorphicHomForms.regular O ≤ k.smoothHomForms.regular O)
    (law : k.SiteDolbeaultLaw D hinv) : Calculus k where
  smoothHom := k.smoothHomForms
  oneForms := k.smoothOneForms
  twoForms := two
  dbar := D
  holSmooth := hs
  transitions := trans
  inverseHol := hinv
  coordinateLaw := law
  smoothCoefficients := k.smoothHom_chartCoefficients hinv
  localOne := k.smoothOne_coverLocal

/-- All four regularity fields for the image proof of Theorem 3.5 follow
from the concrete degree-zero and degree-one smooth coefficient models. -/
def chartImageAnalysis (C : Calculus k) (hM : C.smoothHom = k.smoothHomForms)
    (hQ : C.oneForms = k.smoothOneForms) : C.ImageAnalysis :=
  k.smoothHom_imageAnalysis C hM (hQ.symm ▸ k.smoothOne_local)

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

theorem theorem_3_5_smooth (C : Calculus k) (hM : C.smoothHom = k.smoothHomForms)
    (hQ : C.oneForms = k.smoothOneForms) (nabla : C.PureConnection) :
    C.extensionClass = C.curvatureClassViaImage (k.chartImageAnalysis C hM hQ) nabla :=
  C.theorem_3_5_image _ nabla

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
