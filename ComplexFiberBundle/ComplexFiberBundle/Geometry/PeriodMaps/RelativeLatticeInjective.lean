import ComplexFiberBundle.Geometry.PeriodMaps.HolomorphicUnitExponential
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  {V : Opens S} {s : S}

/-- A neighborhood of the full compact fiber contains the inverse image of
a smaller neighborhood of its base point. -/
private lemma over_smaller_open (p : Products f) (hs : s ∈ V) (Q : X → Prop)
    (hQ : ∀ x, f x = s → ∀ᶠ y in 𝓝 x, Q y) :
    ∃ W : Opens S, s ∈ W ∧ W ≤ V ∧ ∀ x, f x ∈ W → Q x := by
  let b := p.chart s
  obtain ⟨U,J,B,r,ho,hu,_,hB,hr⟩ := b.cofinal (fun _ : Unit => {y | Q y})
    (fun x hx => ⟨(),hQ x hx⟩)
  refine ⟨(⟨U,ho⟩ : Opens S) ⊓ (⟨b.U,b.openSet⟩ : Opens S) ⊓ V,
    ⟨⟨hu,b.center⟩,hs⟩,inf_le_right,?_⟩
  intro x hx
  let z : ↥(f ⁻¹' b.U) := ⟨x,hx.1.2⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hB (mem_univ (b.chart z).2))
  obtain ⟨hj,he⟩ := mem_iUnion.mp hj
  have hh : (b.chart z).1.val ∈ U := by rw [b.over z]; exact hx.1.1
  have h : back b (b.chart z).1.val (b.chart z).1.property (b.chart z).2 ∈ {y | Q y} :=
    back_mem b _ _ _ (hr j hj ⟨hh,subset_closure he⟩)
  change Q (b.chart.symm (b.chart z)).val at h
  rwa [b.chart.symm_apply_apply] at h

private lemma avoids_floor_cut (g : X → ℂ) (a : X → X → ℤ) (θ : ℝ)
    (ht : θ ∈ Ioo (0 : ℝ) 1) (x : X)
    (hc : ContinuousAt (fun y => g y - (a x y : ℂ)) x)
    (hx : Int.fract (g x).re ≠ θ) :
    (∀ᶠ y in 𝓝 x, Int.fract (g y).re ≠ θ) ∧
    ∃ n : ℤ, ∀ᶠ y in 𝓝 x, a x y - ⌊(g y).re - θ⌋ = n := by
  let v := fun y => (g y - (a x y : ℂ)).re - θ
  let m := ⌊v x⌋
  have hv : ContinuousAt v x :=
    (Complex.continuous_re.continuousAt.comp hc).sub continuousAt_const
  have eq (y) : (g y).re - θ = v y + (a x y : ℝ) := by
    simp only [v,Complex.sub_re,Complex.intCast_re]
    abel
  have hs : (m : ℝ) < v x := by
    refine lt_of_le_of_ne (Int.floor_le _) ?_
    intro h
    apply hx
    refine Int.fract_eq_iff.mpr ⟨ht.1.le,ht.2,m+a x x,?_⟩
    rw [eq x,Int.cast_add,h]
  have he : ∀ᶠ y in 𝓝 x, v y ∈ Ioo (m : ℝ) (m+1) :=
    hv.eventually (isOpen_Ioo.eventually_mem ⟨hs,Int.lt_floor_add_one _⟩)
  have hfloor (y) (hy : v y ∈ Ioo (m : ℝ) (m+1)) :
      ⌊(g y).re - θ⌋ = m + a x y := by
    rw [eq y,Int.floor_add_intCast,Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩]
  constructor
  · filter_upwards [he] with y hy
    intro e
    obtain ⟨_,_,n,hn⟩ := Int.fract_eq_iff.mp e
    have h := hfloor y hy
    rw [hn,Int.floor_intCast] at h
    have h' := eq y
    rw [hn,h,Int.cast_add] at h'
    exact hy.1.ne (add_right_cancel h')
  · refine ⟨-m,?_⟩
    filter_upwards [he] with y hy
    rw [hfloor y hy]
    abel

variable (D E : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [ChartedSpace D X] [IsManifold 𝓘(ℂ,D) 1 X]
  [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S]
  (family : SmoothProjectiveCurves f)
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))

include family hf surj in
private lemma exists_floor_cut (hs : s ∈ V) (g : X → ℂ) (a : X → X → ℤ)
    (hg : ∀ x, f x ∈ V → (fun y => g y - (a x y : ℂ)) ∈ oxCoeff D X x) :
    ∃ θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 ∧ ∀ x, f x = s → Int.fract (g x).re ≠ θ := by
  let v := uval ∘ expUnit ∘ g
  have hv (x : X) (hx : f x ∈ V) :
      MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) v x := by
    have h : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤
        (fun y => g y - (a x y : ℂ)) z := hg x hx
    have he : v = uval ∘ expUnit ∘ (fun y => g y - (a x y : ℂ)) := by
      funext y
      simp only [v,Function.comp_apply,map_sub,expUnit_int,sub_zero]
    rw [he]
    exact (expUnit_contMDiff D h.self_of_nhds).mdifferentiableAt (by simp)
  let B := {x : X // f x = s}
  let : CompactSpace B := (CompactFamilyCharts.compact_regular family s).1
  let u := fun x : B => Int.fract (g x.val).re
  have hu : IsLocallyConstant u := by
    refine (IsLocallyConstant.iff_eventually_eq u).mpr ?_
    intro x
    have h := constant_on_fiber D E family hf surj V v hv x.val
      (by rw [x.property]; exact hs)
    filter_upwards [(continuous_subtype_val.continuousAt (x := x)).eventually h] with y hy
    have he : expUnit (g y.val) = expUnit (g x.val) :=
      uval_inj (hy (y.property.trans x.property.symm))
    obtain ⟨n,hn⟩ := (expUnit_eq_iff _ _).mp he
    exact Int.fract_eq_fract.mpr ⟨n,by
      simpa only [Complex.sub_re, Complex.intCast_re] using congrArg Complex.re hn⟩
  obtain ⟨θ,ht,h⟩ := (Ioo_infinite (show (0 : ℝ) < 1 from zero_lt_one)).exists_notMem_finite
    hu.range_finite
  exact ⟨θ,ht,fun x hx he => h ⟨⟨x,hx⟩,he⟩⟩

include family hf surj in
/-- A complex correction for an integral class can be replaced, after
shrinking around a fiber, by a single integral correction. The cut is
chosen simultaneously for all components of that fiber. -/
theorem integer_correction (hs : s ∈ V) (g : X → ℂ) (a : X → X → ℤ)
    (hg : ∀ x, f x ∈ V → (fun y => g y - (a x y : ℂ)) ∈ oxCoeff D X x) :
    ∃ W : Opens S, s ∈ W ∧ W ≤ V ∧ ∃ u : X → ℤ,
      ∀ x, f x ∈ W → a x - u ∈ invCoeff f integerGerms integerCoordinates x := by
  obtain ⟨θ,ht,hθ⟩ := exists_floor_cut D E family hf surj hs g a hg
  have hc (x : X) (hx : f x ∈ V) :
      ContinuousAt (fun y => g y - (a x y : ℂ)) x := by
    have h : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤
        (fun y => g y - (a x y : ℂ)) z := hg x hx
    exact h.self_of_nhds.continuousAt
  obtain ⟨W,hw,i,hW⟩ := over_smaller_open (productsOfCurve family) hs
    (fun x => Int.fract (g x).re ≠ θ) (fun x hx =>
      (avoids_floor_cut g a θ ht x (hc x (by rw [hx]; exact hs)) (hθ x hx)).1)
  refine ⟨W,hw,i,fun y => ⌊(g y).re - θ⌋,fun x hx => ?_⟩
  exact (invCoeff_integer_iff family.continuous x _).mpr
    (avoids_floor_cut g a θ ht x (hc x (i hx)) (hW x hx)).2

include family hf surj in
private lemma integer_germ_of_local_equality
    (hs : s ∈ V)
    (a b : HOne (invCoeff f integerGerms integerCoordinates) (preOpen family.continuous V))
    (ha : (integerToOx D family.continuous).mapHOne _ a =
          (integerToOx D family.continuous).mapHOne _ b) :
    openGerm family.continuous _ V a hs = openGerm family.continuous _ V b hs := by
  revert ha
  refine Quot.inductionOn a ?_
  intro p
  refine Quot.inductionOn b ?_
  intro q
  let m := integerToOx D family.continuous
  intro e
  obtain ⟨g,hg⟩ := (eq_classes (m.mapCode p) (m.mapCode q)).mp e
  let a := fun x => q.rep x - p.rep x
  have he (x : X) (hx : f x ∈ V) : (fun y => g y - (a x y : ℂ)) ∈ oxCoeff D X x := by
    have hh := (oxCoeff D X x).neg_mem (hg x hx)
    rw [neg_sub] at hh
    have eq : (m.mapCode q).rep x - (m.mapCode p).rep x = fun y => (a x y : ℂ) := by
      funext y
      exact (Int.cast_sub (R := ℂ) (q.rep x y) (p.rep x y)).symm
    rw [eq] at hh
    exact hh
  obtain ⟨W,hw,i,u,h⟩ := integer_correction D E family hf surj hs g a he
  apply (openGerms_equal family.continuous _ _ hs hs).mpr
  exact ⟨W,hw,i,i,Quot.sound ⟨u,h⟩⟩

include family hf surj in
/-- Injectivity of the actual integral-to-holomorphic morphism on the
first higher direct image, without a connected-fiber assumption. -/
theorem integerToOx_injective (s : S) :
    Function.Injective ((integerToOx D family.continuous).mapGerm family.continuous s) := by
  intro a b
  refine Quot.inductionOn a ?_
  rintro ⟨V,hs,p⟩
  refine Quot.inductionOn b ?_
  rintro ⟨W,ht,q⟩
  let m := integerToOx D family.continuous
  intro e
  obtain ⟨U,hu,i,j,h⟩ := (openGerms_equal family.continuous
    (m.mapHOne _ p) (m.mapHOne _ q) hs ht).mp e
  rw [m.mapHOne_res,m.mapHOne_res] at h
  have h' := integer_germ_of_local_equality D E family hf surj hu _ _ h
  exact (Quot.sound (r := Shrinks (F := invCoeff f integerGerms integerCoordinates)
    (s := s) family.continuous) ⟨i,rfl⟩).trans
    (h'.trans (Quot.sound (r := Shrinks (F := invCoeff f integerGerms integerCoordinates)
      (s := s) family.continuous) ⟨j,rfl⟩).symm)

include family hf surj in
theorem integerToOx_sections_injective (V : Opens S) :
    Function.Injective ((integerToOx D family.continuous).mapSections family.continuous V) := by
  intro a b e
  apply Subtype.ext
  funext s
  exact integerToOx_injective D E family hf surj s.val
    (congrArg (fun x : continuousSections family.continuous (oxCoeff D X) V => x.val s) e)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
