import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilLineLogarithms
import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveFrames
import ComplexFiberBundle.Analysis.ComplexAnalysis.ComplexRadialPrimitive

/-! # The line connection obstruction on a good cover of a complex curve

Integrating the connection coefficients on coordinate discs shows that the
transition logarithms differ from a holomorphic coboundary by constants.
For the converse from the Chern class, the only Hodge input is surjectivity
from constant to holomorphic cohomology in degree one on the chosen cover.
-/

noncomputable section

open Filter TopologicalSpace Topology Metric
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

open Remak ComplexODE
local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

/-- The degree-one Hodge projection in Čech coordinates. This condition
depends only on the base cover, independently of any bundle. -/
def HodgeProjectionSurjective (O : ι → Opens S) : Prop :=
  ∀ z : ι → ι → S → ℂ,
    (∀ i j, MDifferentiableOn IC IC (z i j) (O i ∩ O j)) →
    (∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → z i j s + z j k s = z i k s) →
    ∃ (F : ι → S → ℂ) (b : ι → ι → ℂ), (∀ i, MDifferentiableOn IC IC (F i) (O i)) ∧
      ∀ i j s, s ∈ O i → s ∈ O j → z i j s = F j s - F i s + b i j

namespace LineTransitionLogs

variable (A : LineTransitionLogs (E := ℂ) O)

/-- Complexification of the Čech first Chern class vanishes. -/
def ChernExact : Prop :=
  ∃ a : ι → ι → ℂ, ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k →
    (A.chernCocycle i j k s : ℂ) = a i j + a j k - a i k

def SplitLogs : Prop :=
  ∃ (F : ι → S → ℂ) (b : ι → ι → ℂ), (∀ i, MDifferentiableOn IC IC (F i) (O i)) ∧
    ∀ i j s, s ∈ O i → s ∈ O j → A.log i j s = F j s - F i s + b i j

theorem chernExact_of_splitLogs (h : A.SplitLogs) : A.ChernExact := by
  obtain ⟨F,b,_,hb⟩ := h
  refine ⟨fun i j => b i j / period, fun i j k s hi hj hk => ?_⟩
  rw [← add_div, ← sub_div, eq_div_iff period_ne_zero,
    A.period_mul_chernCocycle i j k s hi hj hk, hb i j s hi hj, hb j k s hj hk, hb i k s hi hk]
  abel

theorem splitLogs_of_chernExact (hodge : HodgeProjectionSurjective O)
    (h : A.ChernExact) : A.SplitLogs := by
  obtain ⟨a,ha⟩ := h
  let z := fun i j s => A.log i j s - a i j * period
  have hol (i j : ι) : MDifferentiableOn IC IC (z i j) (O i ∩ O j) := by
    intro s hs
    have hn := ((O i).isOpen.inter (O j).isOpen).mem_nhds hs
    exact (((A.holomorphic i j).mdifferentiableAt hn).sub
      mdifferentiableAt_const).mdifferentiableWithinAt
  have closed (i j k : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
      z i j s + z j k s = z i k s := by
    have hp := A.period_mul_chernCocycle i j k s hi hj hk
    rw [ha i j k s hi hj hk, sub_mul, add_mul] at hp
    dsimp only [z]
    linear_combination -hp
  obtain ⟨F,b,hF,hb⟩ := hodge z hol closed
  refine ⟨F,fun i j => b i j + a i j * period,hF,fun i j s hi hj => ?_⟩
  rw [← add_assoc, ← hb i j s hi hj]
  exact (sub_add_cancel _ _).symm

end LineTransitionLogs

namespace Remak.CurveFrames

variable (e : CurveFrames O J)

/-- Integrate a scalar one-form in a disc coordinate. -/
theorem exists_disc_primitive (i : ι) {R : ℝ} (disc : (e.chart i).target = ball 0 R)
    (a : S → ℂ →L[ℂ] ℂ) (ha : MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] ℂ) a (O i)) :
    ∃ F : S → ℂ, MDifferentiableOn IC IC F (O i) ∧ ∀ s ∈ O i, e.D i F s = a s := by
  let f := fun z => a ((e.chart i).symm z) 1
  have hol : DifferentiableOn ℂ f (ball 0 R) := by
    rw [← disc]
    intro z hz
    have hs : (e.chart i).symm z ∈ O i := by
      change (e.chart i).symm z ∈ (O i : Set S)
      rw [← e.source]
      exact (e.chart i).map_target hz
    have hd := ((ha.mdifferentiableAt ((O i).isOpen.mem_nhds hs)).comp z
      ((e.invHol i).mdifferentiableAt ((e.chart i).open_target.mem_nhds hz)))
    exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiableAt.comp z
      (mdifferentiableAt_iff_differentiableAt.mp hd)).differentiableWithinAt
  have hder (s : S) (hs : s ∈ O i) :
      HasDerivAt (radialPrimitive f) (a s 1) (e.chart i s) := by
    have hm := (e.chart i).map_source (e.mem hs)
    rw [disc] at hm
    simpa only [f, (e.chart i).left_inv (e.mem hs)] using
      hasDerivAt_radialPrimitive (hol.contDiffOn isOpen_ball) hm
  refine ⟨radialPrimitive f ∘ e.chart i, ?_, ?_⟩
  · intro s hs
    exact ((hder s hs).differentiableAt.mdifferentiableAt.comp s
      ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hs))).mdifferentiableWithinAt
  · intro s hs
    have heq : (radialPrimitive f ∘ e.chart i) ∘ (e.chart i).symm =ᶠ[𝓝 (e.chart i s)]
        radialPrimitive f := by
      filter_upwards [(e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hs))]
        with z hz
      simp only [Function.comp_apply, (e.chart i).right_inv hz]
    rw [D, heq.fderiv_eq]
    exact ContinuousLinearMap.ext_ring (hder s hs).deriv

/-- A vanishing coordinate differential on a connected overlap forces
a constant. This also works for an empty overlap. -/
theorem overlap_constant (i j : ι) (conn : IsPreconnected ((O i : Set S) ∩ O j))
    (f : S → ℂ) (hf : ∀ s, s ∈ O i → s ∈ O j → MDifferentiableAt IC IC f s)
    (zero : ∀ s, s ∈ O i → s ∈ O j → e.D i f s = 0) :
    ∃ c : ℂ, ∀ s, s ∈ O i → s ∈ O j → f s = c := by
  have ho : IsOpen (e.chart i '' ((O i : Set S) ∩ O j)) := by
    rw [← e.source]
    exact (e.chart i).isOpen_image_source_inter (O j).isOpen
  have hc := conn.image (e.chart i) ((e.chart i).continuousOn.mono
    (fun _ hs => e.mem hs.1))
  have hd : DifferentiableOn ℂ (f ∘ (e.chart i).symm) (e.chart i '' ((O i : Set S) ∩ O j)) := by
    rintro _ ⟨s,⟨hi,hj⟩,rfl⟩
    exact (e.in_chart hi (hf s hi hj)).differentiableWithinAt
  obtain ⟨c,hc'⟩ := ho.exists_is_const_of_fderiv_eq_zero hc hd (by
    rintro _ ⟨s,⟨hi,hj⟩,rfl⟩
    exact zero s hi hj)
  refine ⟨c,fun s hi hj => ?_⟩
  simpa only [Function.comp_apply, (e.chart i).left_inv (e.mem hi)] using
    hc' (e.chart i s) ⟨s,⟨hi,hj⟩,rfl⟩

end Remak.CurveFrames

namespace LineTransitionLogs

attribute [local instance] characterCoefficientModule characterCoefficientTower

variable (A : LineTransitionLogs (E := ℂ) O) (e : CurveFrames O J)
  {G : Type*} [Group G] {g : ι → ι → S → G} {shift : ι → ι → S → ℂ → ℂ}

/-- The residual after choosing additive gauges in the two charts. -/
private theorem residual_D {F : ι → S → ℂ} (hF : ∀ i, MDifferentiableOn IC IC (F i) (O i))
    {s : S} {i j : ι} (hi : s ∈ O i) (hj : s ∈ O j) (v : ℂ) :
    e.D i (fun x => A.log i j x + F i x - F j x) s v =
      e.D i (A.log i j) s v + e.D i (F i) s v - e.D j (F j) s (J i j s v) := by
  have hl := (A.holomorphic i j).mdifferentiableAt
    (((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩)
  have h₁ := (hF i).mdifferentiableAt ((O i).isOpen.mem_nhds hi)
  have h₂ := (hF j).mdifferentiableAt ((O j).isOpen.mem_nhds hj)
  rw [e.D_change hi hj h₂]
  have h := (((e.in_chart hi hl).hasFDerivAt.add
    (e.in_chart hi h₁).hasFDerivAt).sub (e.in_chart hi h₂).hasFDerivAt).fderiv
  exact DFunLike.congr_fun h v

/-- The line law only requires the shift on actual overlaps. -/
def IsLogShift (shift : ι → ι → S → ℂ → ℂ) : Prop :=
  ∀ i j s, s ∈ O i → s ∈ O j → ∀ v, shift i j s v = e.D i (A.log i j) s v

theorem splitLogs_of_forms
    (disc : ∀ i, ∃ R, (e.chart i).target = ball 0 R)
    (conn : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j))
    (law : A.IsLogShift e shift) (a : ConnectionForms O g J shift) : A.SplitLogs := by
  choose R hR using disc
  choose F hF hD using fun i => e.exists_disc_primitive i (hR i) (a.coeff i) (a.hol i)
  have aux (i j : ι) : ∃ c : ℂ, ∀ s, s ∈ O i → s ∈ O j →
      A.log i j s + F i s - F j s = c := by
    apply e.overlap_constant i j (conn i j) (fun x => A.log i j x + F i x - F j x)
    · intro s hi hj
      have hl := (A.holomorphic i j).mdifferentiableAt
        (((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩)
      exact (hl.add ((hF i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))).sub
        ((hF j).mdifferentiableAt ((O j).isOpen.mem_nhds hj))
    · intro s hi hj
      apply ContinuousLinearMap.ext
      intro v
      rw [A.residual_D e hF hi hj, hD i s hi, hD j s hj, a.overlap i j s hi hj,
        characterCoefficient_of, law i j s hi hj, add_comm, sub_self]
      rfl
  choose c hc using aux
  refine ⟨F,c,hF,fun i j s hi hj => ?_⟩
  rw [← hc i j s hi hj]
  abel

theorem forms_of_splitLogs (law : A.IsLogShift e shift) (h : A.SplitLogs) :
    Nonempty (ConnectionForms O g J shift) := by
  obtain ⟨F,b,hF,hb⟩ := h
  refine ⟨⟨fun i => e.D i (F i), fun i s hs => (e.hol_D hs (hF i)).mdifferentiableWithinAt,
    fun i j s hi hj v => ?_⟩⟩
  have heq : (fun x => A.log i j x + F i x - F j x) ∘ (e.chart i).symm
      =ᶠ[𝓝 (e.chart i s)] fun _ => b i j := by
    have ht := (e.chart i).map_source (e.mem hi)
    have hc := (e.chart i).continuousOn_symm.continuousAt ((e.chart i).open_target.mem_nhds ht)
    have hm : (e.chart i).symm (e.chart i s) ∈ ((O i : Set S) ∩ O j) := by
      rw [(e.chart i).left_inv (e.mem hi)]
      exact ⟨hi,hj⟩
    filter_upwards [hc (((O i).isOpen.inter (O j).isOpen).mem_nhds hm)] with z hz
    rw [Function.comp_apply, hb i j _ hz.1 hz.2]
    abel
  have hz : e.D i (fun x => A.log i j x + F i x - F j x) s v = 0 := by
    rw [CurveFrames.D, heq.fderiv_eq, fderiv_const_apply]
    rfl
  rw [A.residual_D e hF hi hj] at hz
  rw [characterCoefficient_of, law i j s hi hj, add_comm]
  exact (sub_eq_zero.mp hz).symm

/-- A line admits holomorphic connection forms iff its complexified
first Chern cocycle is exact. No line degree criterion is assumed. -/
theorem forms_iff_chernExact
    (disc : ∀ i, ∃ R, (e.chart i).target = ball 0 R)
    (conn : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j))
    (hodge : HodgeProjectionSurjective O)
    (law : A.IsLogShift e shift) :
    Nonempty (ConnectionForms O g J shift) ↔ A.ChernExact := by
  constructor
  · rintro ⟨a⟩
    exact A.chernExact_of_splitLogs (A.splitLogs_of_forms e disc conn law a)
  · exact fun h => A.forms_of_splitLogs e law (A.splitLogs_of_chernExact hodge h)

end LineTransitionLogs

end NonlinearHodge.PaperGeometry.Weil
