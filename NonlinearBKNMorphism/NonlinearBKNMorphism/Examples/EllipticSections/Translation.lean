import NonlinearBKNMorphism.Examples.EllipticSections.FlatNonHiggs
import NonlinearBKNMorphism.Examples.Morphisms.Translation
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Translation by a holomorphic map of the square elliptic curve

Example 6.12 starts with a holomorphic map of the quotient. We construct
the entire lift, compute the manifold differential of the translation on
the product, and use the resulting graph forms on the quotient.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square
namespace Shear

open Complex Filter Topology Set MeasureTheory
open GraphDegree.Translation (Lift square πT)
open scoped Manifold ContDiff ComplexConjugate

local notation "R" => 𝓘(ℝ, ℂ)
local notation "C" => 𝓘(ℂ, ℂ)
local notation "X" => (Torus × Torus)
local notation "B" => (ℂ × ℂ)
local notation "RX" => 𝓘(ℝ, B)
local notation "CX" => 𝓘(ℂ, B)

theorem same_lattice (a b : ℂ) : π a = π b ↔ πT a = πT b := by
  rw [GraphDegree.Translation.same_point]
  change QuotientAddGroup.mk a = (QuotientAddGroup.mk b : Torus) ↔ _
  rw [QuotientAddGroup.eq, sub_eq_neg_add]
  change -a + b ∈ Submodule.span ℤ (Set.range basisOneI) ↔ _
  have hr : Set.range (![1, I] : Fin 2 → ℂ) = {1,I} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | h)
      · exact ⟨0,rfl⟩
      · have : z = I := h
        exact ⟨1,this.symm⟩
  rw [Complex.coe_basisOneI, hr]
  rfl

theorem projection_derivative (z : ℂ) : HasMFDerivAt C C π z (ContinuousLinearMap.id ℂ ℂ) := by
  let b := (covering.surjective (π z)).choose
  have hy : π z ∈ (chart b).source := mem_chart_source ℂ (π z)
  obtain ⟨c,hc⟩ := chart_translation _ _ hy
  have hd : HasMFDerivAt C C π z (ContinuousLinearMap.id ℂ ℂ) :=
    ⟨covering.continuous.continuousAt,
      (((hasFDerivAt_id z).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩
  exact hd

private theorem quotient_hol : MDifferentiable C C π :=
  fun z => (projection_derivative z).mdifferentiableAt

variable {ψ : Torus → Torus}

/-- Construct an entire lift starting only from a holomorphic map of the quotient. -/
theorem exists_lift (hψ : MDifferentiable C C ψ) :
    ∃ f : Lift, ∀ z, ψ (π z) = π (f.f z) := by
  let p : ContinuousMap ℂ Torus := ⟨ψ ∘ π, hψ.continuous.comp covering.continuous⟩
  obtain ⟨e,he⟩ := covering.surjective (p 0)
  obtain ⟨F,⟨_,hF⟩,_⟩ := covering.isCoveringMap.existsUnique_continuousMap_lifts p 0 e he
  have eq (z : ℂ) : ψ (π z) = π (F z) := (congrFun hF z).symm
  have hol : Differentiable ℂ F := by
    intro z
    let x := ψ (π z)
    let b := (covering.surjective x).choose
    have hx : x ∈ (chartAt ℂ x).source := mem_chart_source _ _
    have h : π (F z) ∈ (chart b).source := by rw [← eq]; exact hx
    obtain ⟨c,hc⟩ := chart_translation _ _ h
    have local_eq : (fun w => chartAt ℂ x (ψ (π w))) =ᶠ[𝓝 z] fun w => F w + c := by
      simp only [eq]
      exact hc.comp_tendsto (F.continuous.continuousAt (x := z))
    have hc' : MDifferentiableAt C C (chartAt ℂ x) x :=
      (contMDiffOn_chart (I := C) (n := ∞) (x := x) |>.contMDiffAt
        ((chartAt ℂ x).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℂ (fun w => chartAt ℂ x (ψ (π w))) z :=
      mdifferentiableAt_iff_differentiableAt.mp (hc'.comp z ((hψ _).comp z (quotient_hol z)))
    have H : DifferentiableAt ℂ (fun w => F w + c) z := hd.congr_of_eventuallyEq local_eq.symm
    simpa only [add_sub_cancel_right] using H.sub_const c
  have respects : ∀ a b, πT a = πT b → πT (F a) = πT (F b) := by
    intro a b hab
    rw [← same_lattice, ← eq, ← eq, (same_lattice a b).mpr hab]
  exact ⟨⟨F,hol,respects⟩,eq⟩

/-- Compactness of the torus makes the derivative of the entire lift constant. -/
theorem affine_lift (hψ : MDifferentiable C C ψ) :
    ∃ a b : ℂ, ∀ z : ℂ, ψ (π z) = π (z * a + b) := by
  obtain ⟨f,hf⟩ := exists_lift hψ
  let a := deriv f.f 0
  let g := fun z => f.f z - z * a
  have hd (z) : HasDerivAt g 0 z := by
    simpa only [f.derivative_constant, one_mul, sub_self, a] using!
      ((f.hol z).hasDerivAt.sub ((hasDerivAt_id' z).mul_const a))
  refine ⟨a, f.f 0, fun z => ?_⟩
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) z 0
  simp only [g, zero_mul, sub_zero] at he
  rw [hf, sub_eq_iff_eq_add'.mp he]

/-- The inverse is subtraction of the same map on the elliptic base. -/
def translate (ψ : Torus → Torus) : X ≃ X where
  toFun p := (p.1, p.2 + ψ p.1)
  invFun p := (p.1, p.2 - ψ p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem over (p : X) : (translate ψ p).1 = p.1 := rfl

def linear (a : ℂ) : B →L[ℂ] B :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ +
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight a)

theorem linear_apply (a : ℂ) (p : B) : linear a p = (p.1,p.2 + p.1 * a) := rfl

variable {a b : ℂ}

theorem translate_chart (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (p : X) :
    ∃ c : B, (fun y => chartAt B (translate ψ p) (translate ψ ((chartAt B p).symm y)))
      =ᶠ[𝓝 (chartAt B p p)] fun y => linear a y + c := by
  let s := (covering.surjective p.1).choose
  let t := (covering.surjective p.2).choose
  let r := (covering.surjective (p.2 + ψ p.1)).choose
  have hs : p.1 ∈ (chart s).source := mem_chart_source _ _
  have ht : p.2 ∈ (chart t).source := mem_chart_source _ _
  have h₁ : π (chart s p.1) ∈ (chart s).source := by rw [chart_right _ hs]; exact hs
  have h₂ : π (chart t p.2 + (chart s p.1 * a + b)) ∈ (chart r).source := by
    rw [map_add, ← e, chart_right _ ht, chart_right _ hs]
    exact mem_chart_source _ _
  obtain ⟨u,hu⟩ := chart_translation s _ h₁
  obtain ⟨v,hv⟩ := chart_translation r _ h₂
  let f := fun y : B => y.2 + (y.1 * a + b)
  have cf : Continuous f :=
    continuous_snd.add ((continuous_fst.mul continuous_const).add continuous_const)
  refine ⟨(u, b+v), ?_⟩
  change (fun y : B => (chart s ((chart s).symm y.1),
    chart r ((chart t).symm y.2 + ψ ((chart s).symm y.1)))) =ᶠ[𝓝 (chart s p.1,chart t p.2)] _
  simp only [chart_symm, e, ← map_add]
  filter_upwards [continuous_fst.continuousAt.eventually hu,
    cf.continuousAt.eventually hv] with y hy hz
  refine Prod.ext hy ?_
  change chart r (π (f y)) = y.2 + y.1 * a + (b+v)
  rw [hz]
  simp [f,add_assoc]

theorem smooth_translate (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) :
    ContMDiff RX RX ∞ (translate ψ) ∧ ContMDiff CX CX ∞ (translate ψ) := by
  have hct : Continuous ψ := by
    apply (QuotientAddGroup.isQuotientMap_mk lattice).continuous_iff.mpr
    change Continuous (fun z => ψ (π z))
    simp only [e]
    exact covering.continuous.comp ((continuous_id.mul continuous_const).add continuous_const)
  have hc : Continuous (translate ψ) :=
    continuous_fst.prodMk (continuous_snd.add (hct.comp continuous_fst))
  constructor <;> intro p
  · obtain ⟨c,hc'⟩ := translate_chart e p
    refine contMDiffAt_iff.mpr ⟨hc.continuousAt, ?_⟩
    exact ((((linear a).restrictScalars ℝ).contDiff.contDiffAt.add
      contDiffAt_const).congr_of_eventuallyEq hc').contDiffWithinAt
  · obtain ⟨c,hc'⟩ := translate_chart e p
    refine contMDiffAt_iff.mpr ⟨hc.continuousAt, ?_⟩
    exact (((linear a).contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq
      hc').contDiffWithinAt

theorem derivative_translate (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (p : X) (v : B) :
    (mfderiv RX RX (translate ψ) p v : B) = (v.1,v.2 + v.1 * a) := by
  obtain ⟨c,hc⟩ := translate_chart e p
  have hd : HasMFDerivAt RX RX (translate ψ) p ((linear a).restrictScalars ℝ) :=
    ⟨(smooth_translate e).1.continuous.continuousAt,
      ((((linear a).restrictScalars ℝ).hasFDerivAt.add_const c).congr_of_eventuallyEq
        hc).hasFDerivWithinAt⟩
  exact DFunLike.congr_fun hd.mfderiv v

/-- Both directions are holomorphic and smooth on the product quotient. -/
theorem biholomorphic (hψ : MDifferentiable C C ψ) :
    (ContMDiff RX RX ∞ (translate ψ) ∧ ContMDiff CX CX ∞ (translate ψ)) ∧
    (ContMDiff RX RX ∞ (translate ψ).symm ∧ ContMDiff CX CX ∞ (translate ψ).symm) := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  refine ⟨smooth_translate e, ?_⟩
  have he (z : ℂ) : (-ψ) (π z) = π (z * -a + -b) := by
    rw [Pi.neg_apply,e,mul_neg,← neg_add,map_neg]
  have inv : ⇑(translate ψ).symm = translate (-ψ) := by
    funext p
    simp [translate, sub_eq_add_neg]
  rw [inv]
  exact smooth_translate he

/-- Holomorphic derivative of ψ itself in the translation frame. -/
def slope (ψ : Torus → Torus) (s : Torus) : ℂ := mfderiv C C ψ s (1 : ℂ)

theorem slope_eq (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (s : Torus) :
    slope ψ s = a := by
  let t := (covering.surjective s).choose
  let r := (covering.surjective (ψ s)).choose
  have ht : s ∈ (chart t).source := mem_chart_source _ _
  have hr : π (chart t s * a + b) ∈ (chart r).source := by
    rw [← e,chart_right _ ht]
    exact mem_chart_source _ _
  obtain ⟨d,hd⟩ := chart_translation r _ hr
  have hc : (fun z => chartAt ℂ (ψ s) (ψ ((chartAt ℂ s).symm z))) =ᶠ[𝓝 (chartAt ℂ s s)]
      fun z => z * a + b + d := by
    change (fun z => chart r (ψ ((chart t).symm z))) =ᶠ[𝓝 (chart t s)] _
    simp only [chart_symm,e]
    exact hd.comp_tendsto (((continuous_id.mul continuous_const).add continuous_const).continuousAt)
  have hct : Continuous ψ := by
    apply (QuotientAddGroup.isQuotientMap_mk lattice).continuous_iff.mpr
    change Continuous (fun z => ψ (π z))
    simp only [e]
    exact covering.continuous.comp ((continuous_id.mul continuous_const).add continuous_const)
  have hd' : HasDerivAt (fun z : ℂ => z * a + b + d) a (chart t s) := by
    simpa only [one_mul] using (((hasDerivAt_id' (chart t s)).mul_const a).add_const b).add_const d
  have H : HasMFDerivAt C C ψ s (ContinuousLinearMap.toSpanSingleton ℂ a) :=
    ⟨hct.continuousAt, (hd'.hasFDerivAt.congr_of_eventuallyEq hc).hasFDerivWithinAt⟩
  exact (DFunLike.congr_fun H.mfderiv (1:ℂ)).trans (one_smul ℂ a)

/-- The flat morphism equation with the product connection on both copies. -/
def IsFlat (ψ : Torus → Torus) : Prop :=
  ∀ (p : X) (v : ℂ), mfderiv RX RX (translate ψ) p ((graphConnection 0).lift p v) =
    (graphConnection 0).lift (translate ψ p) v

theorem flat_iff_slope (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) :
    IsFlat ψ ↔ a = 0 := by
  constructor
  · intro h
    have q : (mfderiv RX RX (translate ψ) (0,0) ((1:ℂ),0) : B) = (1,0) := h (0,0) 1
    rw [derivative_translate e] at q
    simpa using congrArg Prod.snd q
  · intro h p v
    change (mfderiv RX RX (translate ψ) p (v,0) : B) = (v,0)
    rw [derivative_translate e,h,mul_zero,add_zero]

theorem flat_iff_constant (hψ : MDifferentiable C C ψ) :
    IsFlat ψ ↔ ∀ x y, ψ x = ψ y := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  rw [flat_iff_slope e]
  constructor
  · rintro rfl x y
    obtain ⟨s,rfl⟩ := covering.surjective x
    obtain ⟨t,rfl⟩ := covering.surjective y
    rw [e s, e t, mul_zero, mul_zero]
  · intro h
    have eq : ψ = fun _ => ψ 0 := funext fun x => h x 0
    rw [← slope_eq e 0, eq, slope, mfderiv_const]
    rfl

/-- Derivative on both factors of the graph, using the projection to the
vertical component of each product connection. -/
def relativeDerivative (ψ : Torus → Torus) (p : X) (v : B) : B :=
  (v.2, (mfderiv RX RX (translate ψ) p v : B).2)

theorem relativeDerivative_eq (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (p : X) (v : B) :
    relativeDerivative ψ p v = (v.2, v.2 + v.1 * a) := by
  rw [relativeDerivative, derivative_translate e]

theorem vertical_graph (hψ : MDifferentiable C C ψ) (p : X) (v : ℂ) :
    relativeDerivative ψ p (0,v) = (v,v) := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  simp only [relativeDerivative_eq e, zero_mul, add_zero]

def totalDerivative (ψ : Torus → Torus) (p : X) : B →L[ℝ] B := mfderiv RX RX (translate ψ) p

/-- The product complex structures and the zero Higgs fields satisfy both
morphism equations, before restricting to the fibers. -/
theorem higgs_equations (hψ : MDifferentiable C C ψ) (p : X) (v : B) :
    totalDerivative ψ p (I • v) = I • totalDerivative ψ p v ∧
    totalDerivative ψ p 0 = 0 := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  constructor
  · have h (w : B) : totalDerivative ψ p w = (w.1,w.2 + w.1 * a) :=
      derivative_translate e p w
    rw [h,h]
    change (I * v.1,I * v.2 + I * v.1 * a) = (I * v.1,I * (v.2 + v.1 * a))
    rw [mul_add, mul_assoc]
  · exact map_zero _

open GraphDegree.Translation.Lift (tangentPart tangentPart_eq)

def pairArea (v w : B) := area v.1 w.1 + area v.2 w.2

def ambientPull (ψ : Torus → Torus) (p : X) (v w : B) :=
  pairArea (relativeDerivative ψ p v) (relativeDerivative ψ p w)

def partialPull (ψ : Torus → Torus) (p : X) (v w : B) :=
  pairArea (tangentPart (relativeDerivative ψ p v)) (tangentPart (relativeDerivative ψ p w))

def pullArea (ψ : Torus → Torus) (s : Torus) (v w : ℂ) :=
  area (mfderiv C C ψ s v) (mfderiv C C ψ s w)

theorem pullArea_eq (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (s : Torus) (v w : ℂ) :
    pullArea ψ s v w = area (v*a) (w*a) := by
  let D : ℂ →L[ℂ] ℂ := mfderiv C C ψ s
  have he (v : ℂ) : D v = v * a := by
    have h : D 1 = a := slope_eq e s
    simpa only [smul_eq_mul, mul_one,h] using D.map_smul v 1
  exact congrArg₂ area (he v) (he w)

private theorem pair_difference (z d w t : ℂ) :
    pairArea (z,z+d) (w,w+t) -
      pairArea (tangentPart (z,z+d)) (tangentPart (w,w+t)) = area d t / 2 := by
  rw [tangentPart_eq,tangentPart_eq]
  simp [pairArea,area]
  ring

/-- The equality of two-forms includes all mixed and vertical coefficients. -/
theorem form_identity (hψ : MDifferentiable C C ψ) (p : X) (v w : B) :
    ambientPull ψ p v w - partialPull ψ p v w = pullArea ψ p.1 v.1 w.1 / 2 := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  simp only [ambientPull,partialPull,relativeDerivative_eq e,pullArea_eq e]
  exact pair_difference _ _ _ _

def sourceForm (l : ℝ) (v w : B) := area v.2 w.2 + l * area v.1 w.1

/-- The coefficient of the exterior product in the oriented real basis
ds₁, ds₂, dz₁, dz₂, using all six shuffles of two pairs. -/
def wedgeDensity (ψ : Torus → Torus) (l : ℝ) (p : X) :=
  Subexamples.Conic.Elliptic.wedge (ambientPull ψ p - partialPull ψ p) (sourceForm l)
    (1,0) (I,0) (0,1) (0,I)

theorem wedgeDensity_eq (hψ : MDifferentiable C C ψ) (l : ℝ) (p : X) :
    wedgeDensity ψ l p = pullArea ψ p.1 1 I / 2 := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  simp only [wedgeDensity,Subexamples.Conic.Elliptic.wedge,Pi.sub_apply,form_identity hψ,
    pullArea_eq e]
  simp [sourceForm,area]

local instance : CompactSpace Torus := compact

def fullTorus : TopologicalSpace.PositiveCompacts Torus :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Translation-invariant area with fundamental square of mass one. -/
def flatArea : Measure Torus := Measure.addHaarMeasure fullTorus

instance : flatArea.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure fullTorus
instance : IsProbabilityMeasure flatArea := ⟨Measure.addHaarMeasure_self (K₀ := fullTorus)⟩

def areaDegree (ψ : Torus → Torus) := ∫ s, pullArea ψ s 1 I ∂flatArea

def graphDegree (ψ : Torus → Torus) (l : ℝ) :=
  ∫ p, wedgeDensity ψ l p ∂flatArea.prod flatArea

theorem area_eq (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) (s : Torus) :
    pullArea ψ s 1 I = ‖a‖ ^ 2 := by
  rw [pullArea_eq e,one_mul]
  exact DegreeChange.area_complex a

theorem areaDegree_eq (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) :
    areaDegree ψ = ‖a‖ ^ 2 := by
  simp only [areaDegree,area_eq e]
  simp

theorem degree_formula (hψ : MDifferentiable C C ψ) (l : ℝ) :
    graphDegree ψ l = areaDegree ψ / 2 := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  simp only [graphDegree,wedgeDensity_eq hψ,area_eq e,areaDegree_eq e]
  simp

theorem degree_zero_iff (hψ : MDifferentiable C C ψ) (l : ℝ) :
    graphDegree ψ l = 0 ↔ IsFlat ψ := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  rw [degree_formula hψ,areaDegree_eq e,flat_iff_slope e]
  simp

theorem slope_lattice (e : ∀ z : ℂ, ψ (π z) = π (z * a + b)) : a ∈ lattice := by
  have h : π 1 = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    ((lattice_iff 1).mpr ⟨⟨1, by simp⟩,⟨0, by simp⟩⟩)
  have eh := congrArg ψ (show π 1 = π 0 by rw [h,map_zero])
  rw [e, e, zero_mul, one_mul, zero_add, map_add] at eh
  exact (QuotientAddGroup.eq_zero_iff _).mp (add_eq_right.mp eh)

/-- The integrated degree is the squared length of the Gaussian integer
acting on the period lattice. -/
theorem degree_gaussian (hψ : MDifferentiable C C ψ) :
    ∃ m n : ℤ, areaDegree ψ = (m:ℝ)^2 + (n:ℝ)^2 := by
  obtain ⟨a,b,e⟩ := affine_lift hψ
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := (lattice_iff a).mp (slope_lattice e)
  refine ⟨m,n,?_⟩
  rw [hm,hn,areaDegree_eq e,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Example 6.12. These conclusions hold for every holomorphic map ψ
on the elliptic curve and each positive horizontal metric coefficient. -/
theorem example612 (hψ : MDifferentiable C C ψ) (l : ℝ) (_hl : 0 < l) :
    ContMDiff CX CX ∞ (translate ψ) ∧ ContMDiff CX CX ∞ (translate ψ).symm ∧
    (∀ p : X, (translate ψ p).1 = p.1) ∧
    (∀ (p : X) (v : B), totalDerivative ψ p (I • v) = I • totalDerivative ψ p v ∧
      totalDerivative ψ p 0 = 0) ∧
    (IsFlat ψ ↔ ∀ x y, ψ x = ψ y) ∧
    graphDegree ψ l = areaDegree ψ / 2 ∧
    0 ≤ graphDegree ψ l ∧ (graphDegree ψ l = 0 ↔ ∀ x y, ψ x = ψ y) := by
  obtain ⟨h₁,h₂⟩ := biholomorphic hψ
  refine ⟨h₁.2,h₂.2,over,higgs_equations hψ,flat_iff_constant hψ,degree_formula hψ l,?_,
    (degree_zero_iff hψ l).trans (flat_iff_constant hψ)⟩
  obtain ⟨a,b,e⟩ := affine_lift hψ
  rw [degree_formula hψ,areaDegree_eq e]
  positivity

theorem identity_not_flat (l : ℝ) : ¬ IsFlat id ∧ graphDegree id l = 1/2 := by
  have e (z : ℂ) : id (π z) = π (z * 1 + 0) := by simp
  rw [flat_iff_slope e, degree_formula mdifferentiable_id, areaDegree_eq e]
  simp

end Shear
end NonlinearBKNMorphism.Examples.Square
