import ComplexFiberBundle.Geometry.ComplexBundles.OneFormMatrix
import ComplexFiberBundle.Cohomology.Dolbeault.SecondDolbeaultPullback

/-! # Smooth coefficient-valued two-forms in the adapted tangent frames -/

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

local notation "Ω" => TangentForms.Omega02 (E := E) (B := B) f
local notation "A" => B × Module.Dual ℂ V

/-- Evaluation of a form at a fixed chart direction and dual coefficient.
The zero extension outside the coordinate domain only specifies a total function. -/
def twoFormCoordinate (O : Opens X) (i : ι) (a : A) (u v : B × V) :
    Raw Ω O →ₗ[ℂ] ((B × V) → ℂ) := by
  classical
  refine { toFun := fun r z => if h : (k.chart i).symm z ∈ O ∧ (k.chart i).symm z ∈ U.U i then
              k.coefficientEval i ⟨_,h.2⟩ a ((r ⟨_,h.1⟩).val
                ((k.totalD i ⟨_,h.2⟩).symm u) ((k.totalD i ⟨_,h.2⟩).symm v)) else 0
           map_add' := ?_
           map_smul' := ?_ }
  · intro r t
    funext z
    simp only [Pi.add_apply]
    split
    next h => exact map_add (k.coefficientEval i ⟨_,h.2⟩ a) _ _
    next => simp
  · intro c r
    funext z
    simp only [Pi.smul_apply, RingHom.id_apply]
    split
    next h => exact map_smul (k.coefficientEval i ⟨_,h.2⟩ a) c _
    next => simp

def SmoothTwoFormOn (O : Opens X) (r : Raw Ω O) : Prop :=
  ∀ i (x : O), x.val ∈ U.U i → ∀ (a : A) (u v : B × V),
    ContDiffAt ℝ ∞ (k.twoFormCoordinate O i a u v r) (k.chart i x.val)

omit [NormedSpace ℝ B] [NormedSpace ℝ V] in
theorem twoFormCoordinate_restrict {O J : Opens X} (j : J ≤ O) (r : Raw Ω O)
    (i : ι) (x : J) (hi : x.val ∈ U.U i) (a : A) (u v : B × V) :
    k.twoFormCoordinate J i a u v (restrictFn j r) =ᶠ[𝓝 (k.chart i x.val)]
      k.twoFormCoordinate O i a u v r := by
  classical
  filter_upwards [k.eventually_inverse_mem J i x.property hi,
    k.eventually_inverse_mem (U.U i) i hi hi] with z hz hu
  change (if h : _ ∈ J ∧ _ ∈ U.U i then _ else _) = (if h : _ ∈ O ∧ _ ∈ U.U i then _ else _)
  rw [dite_eq_left (And.intro hz hu)]
  split
  · rfl
  · exact (by rename_i hn; exact (hn ⟨j hz, hu⟩).elim)

def smoothTwoForms : Forms Ω where
  regular O := {
    carrier := {r | k.SmoothTwoFormOn O r}
    zero_mem' := by
      intro i x hi a u v
      rw [map_zero]
      exact contDiffAt_const
    add_mem' := by
      intro r t hr ht i x hi a u v
      rw [map_add]
      exact (hr i x hi a u v).add (ht i x hi a u v)
    smul_mem' := by
      intro c r hr i x hi a u v
      rw [map_smul]
      exact (hr i x hi a u v).const_smul c }
  restrict_mem := by
    intro O J j r hr i x hi a u v
    exact (hr i ⟨x.val,j x.property⟩ hi a u v).congr_of_eventuallyEq
      (k.twoFormCoordinate_restrict j r i x hi a u v)

theorem smoothTwo_local : AnalyticResolution.Local (X := TopCat.of X) k.smoothTwoForms := by
  intro O r hr i x hi a u v
  obtain ⟨J, hx, j, hJ⟩ := hr x
  exact (hJ i ⟨x.val,hx⟩ hi a u v).congr_of_eventuallyEq
    (k.twoFormCoordinate_restrict j r i ⟨x.val,hx⟩ hi a u v).symm

theorem smoothTwo_coverLocal : GlobalDolbeault.LocalRegularity U k.smoothTwoForms := by
  intro r hr
  apply k.smoothTwo_local
  intro x
  obtain ⟨i, hi⟩ := U.covers x.val
  exact ⟨U.U i, hi, le_top, hr i⟩

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]

local notation "Ω₁" => TangentForms.Omega01 (E := E) (B := B) f
local notation "W" => (B →L[ℂ] B × V)

/-- Any section represented by the exterior Dolbeault derivative of a smooth
one-form in all charts is a smooth two-form. -/
theorem smoothTwoForms_of_dbarOne (O : Opens X) (r : Section k.smoothOneForms O) (t : Raw Ω O)
    (rep : ∀ (i : ι) (x : O) (hi : x.val ∈ U.U i) (u v : B × V),
      k.packCoeff i ⟨x.val,hi⟩ ((t x).val ((k.totalD i ⟨x.val,hi⟩).symm u)
        ((k.totalD i ⟨x.val,hi⟩).symm v)) =
      LocalDolbeault.dbarOne (fun z w => k.oneFormMatrix O r.val i z w) (k.chart i x.val) u v) :
    t ∈ k.smoothTwoForms.regular O := by
  classical
  intro i x hi a u v
  let p := k.chart i x.val
  let D := fun z => LocalDolbeault.dbarOne (fun z w => k.oneFormMatrix O r.val i z w) z u v
  let L : W →L[ℂ] ℂ := (LinearMap.toContinuousLinearMap a.2).comp
    ((ContinuousLinearMap.snd ℂ B V).comp (ContinuousLinearMap.apply ℂ (B × V) a.1))
  have hd : ContDiffAt ℝ ∞ D p :=
    LocalDolbeault.smooth_dbarOne (fun w => (k.contDiffAt_oneFormMatrix O r i x hi).clm_apply
      (contDiffAt_const (c := w))) u v
  apply ((L.restrictScalars ℝ).contDiff.contDiffAt.comp p hd).congr_of_eventuallyEq
  have hs : x.val ∈ (k.chart i).source := (k.source i).symm ▸ hi
  filter_upwards [k.eventually_inverse_mem O i x.property hi,
    k.eventually_inverse_mem (U.U i) i hi hi,
    (k.chart i).open_target.mem_nhds ((k.chart i).map_source hs)] with z hz hzi ht
  let y : O := ⟨(k.chart i).symm z,hz⟩
  have he := congrArg L (rep i y hzi u v)
  rw [show k.chart i y.val = z from (k.chart i).right_inv ht] at he
  change (if h : _ ∈ O ∧ _ ∈ U.U i then _ else _) = _
  rw [dite_eq_left (And.intro hz hzi)]
  exact he

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
