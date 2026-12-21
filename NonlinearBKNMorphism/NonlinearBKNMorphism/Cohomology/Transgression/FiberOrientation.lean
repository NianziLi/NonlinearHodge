import NonlinearBKNMorphism.Cohomology.Transgression.CanonicalPushforward
import NonlinearBKNMorphism.Cohomology.Sections.PowerOrientation
import NonlinearBKNMorphism.Geometry.Coupling.FiberMean

/-!
# Canonical orientation from the complex fibers

The pullback of a positive form to a parametrized fiber has a strictly
positive density. Comparing top forms on the kernel of the differential
transfers this to every adapted chart, without a complex chart on the
total space. Any two fiberwise Hermitian metrics give the same sign.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open Set Coupling.Global
open scoped Manifold ContDiff

section Algebra

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] {n : ℕ}

/-- Restrict top-degree tensors to the kernel and compare with any
independent vertical tuple, including the empty tuple. -/
theorem vertical_factor (d : (B × V) →L[ℝ] B) (hd : Function.Surjective d)
    (hn : Module.finrank ℝ V = n) (v w : Fin n → B × V) (hv : LinearIndependent ℝ v)
    (hv' : ∀ i, d (v i) = 0) (hw : ∀ i, d (w i) = 0) :
    ∃ c : ℝ, ∀ α : (B × V) [⋀^Fin n]→L[ℝ] ℝ, α w = α v * c := by
  let K := LinearMap.ker d.toLinearMap
  have hdim : Module.finrank ℝ K = n := by
    have he := d.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hd, finrank_top, Module.finrank_prod, hn] at he
    exact Nat.add_left_cancel he
  let a : Fin n → K := fun i => ⟨v i,hv' i⟩
  let b : Fin n → K := fun i => ⟨w i,hw i⟩
  have ha : LinearIndependent ℝ a := LinearIndependent.of_comp K.subtype hv
  let e := basisOfLinearIndependentOfCardEqFinrank' a ha ((Fintype.card_fin _).trans hdim.symm)
  refine ⟨e.det b,fun α => ?_⟩
  let A := α.toAlternatingMap.compLinearMap K.subtype
  have he : A b = A e * e.det b := DFunLike.congr_fun (A.eq_smul_basis_det e) b
  rw [show ⇑e = a from coe_basisOfLinearIndependentOfCardEqFinrank' ..] at he
  exact he

end Algebra

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℂ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    {f : X → S} {O R : Subfibrations.TwoForm (B × V) X}
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (onto : ∀ x, Function.Surjective (D (B × V) B f x))

local instance realDimV : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

include hf onto

/-- On a single fiber, the two vertical powers differ by a positive
factor in every independent vertical frame. -/
theorem vertical_power_ratio {s : S} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) 1 Y]
    (F : FiberSlice V Y f s O)
    (hR : Subfibrations.Hermitian (baseComplex V Y) (Subfibrations.pullTwo V F.incl R))
    (y : Y) (v : Fin (2*(Module.finrank ℂ V)) → B × V) (hv : LinearIndependent ℝ v)
    (hv' : ∀ i, D (B × V) B f (F.incl y) (v i) = 0) :
    exteriorPower (Module.finrank ℂ V) (val O (F.incl y)) v ≠ 0 ∧
    ∃ r : ℝ, 0 < r ∧ exteriorPower (Module.finrank ℂ V) (val R (F.incl y)) v =
      r * exteriorPower (Module.finrank ℂ V) (val O (F.incl y)) v := by
  let : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
  let a := D V V (chartAt V y).symm (chartAt V y y) ∘ realReference V
  let w := D V (B × V) F.incl y ∘ a
  have hn : Module.finrank ℝ V = 2*(Module.finrank ℂ V) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
  obtain ⟨c,hc⟩ := vertical_factor _ (onto (F.incl y)) hn v w hv hv'
    (fun i => F.vertical hf y (a i))
  have he (T : Subfibrations.TwoForm (B × V) X) :
      exteriorPower (Module.finrank ℂ V) (val (Subfibrations.pullTwo V F.incl T) y) a =
        exteriorPower (Module.finrank ℂ V) (val T (F.incl y)) v * c := by
    change exteriorPower (Module.finrank ℂ V) ((val T (F.incl y)).compContinuousLinearMap
      (D V (B × V) F.incl y)) a = _
    rw [exteriorPower_comp]
    exact hc _
  have hO : Subfibrations.Hermitian (baseComplex V Y) (Subfibrations.pullTwo V F.incl O) :=
    F.positive
  have ho := (baseMetric _ hO).density_pos (realReference V) (Module.finrank ℂ V) y y (mem_chart_source V y)
  have hr := (baseMetric _ hR).density_pos (realReference V) (Module.finrank ℂ V) y y (mem_chart_source V y)
  have ha := topPower_density hO (unitaryFrame_spec _ hO) (realReference V)
    y y (mem_chart_source V y)
  rw [← ha, he O] at ho
  have nz := abs_pos.mp ho
  have eq := topPower_ratio hO hR (realReference V) y y (mem_chart_source V y)
  dsimp only at eq
  rw [he R,he O,← mul_assoc] at eq
  refine ⟨left_ne_zero_of_mul nz,_,?_,mul_right_cancel₀ (right_ne_zero_of_mul nz) eq⟩
  exact div_pos hr ((baseMetric _ hO).density_pos (realReference V) (Module.finrank ℂ V) y y (mem_chart_source V y))

variable {Y : S → Type*} [∀ s, TopologicalSpace (Y s)]
    [∀ s, ChartedSpace V (Y s)] [∀ s, IsManifold 𝓘(ℂ,V) 1 (Y s)]
    (F : ∀ s, FiberSlice V (Y s) f s O)

include F

/-- The orientability hypothesis in the geometric pushforward follows
from positivity on the complex fibers. -/
theorem vertical_power_ne (x : X) (v : Fin (2*(Module.finrank ℂ V)) → B × V)
    (hv : LinearIndependent ℝ v) (hv' : ∀ i, D (B × V) B f x (v i) = 0) :
    exteriorPower (Module.finrank ℂ V) (val O x) v ≠ 0 := by
  let y := (F (f x)).e.symm ⟨x,rfl⟩
  have he : (F (f x)).incl y = x := congrArg Subtype.val ((F (f x)).e.apply_symm_apply _)
  have h := vertical_power_ratio hf onto (F (f x)) (R := O) (F (f x)).positive y v hv
  rw [he] at h
  exact (h hv').1

theorem vertical_sign
    (hR : ∀ s, Subfibrations.Hermitian (baseComplex V (Y s))
      (Subfibrations.pullTwo V (F s).incl R))
    (x : X) (v : Fin (2*(Module.finrank ℂ V)) → B × V)
    (hv : LinearIndependent ℝ v) (hv' : ∀ i, D (B × V) B f x (v i) = 0) :
    Real.sign (exteriorPower (Module.finrank ℂ V) (val R x) v) = Real.sign (exteriorPower (Module.finrank ℂ V) (val O x) v) := by
  let y := (F (f x)).e.symm ⟨x,rfl⟩
  have he : (F (f x)).incl y = x := congrArg Subtype.val ((F (f x)).e.apply_symm_apply _)
  have h := vertical_power_ratio hf onto (F (f x)) (hR (f x)) y v hv
  rw [he] at h
  obtain ⟨hne,r,hr,heq⟩ := h hv'
  rw [heq]
  rcases lt_or_gt_of_ne hne with ha | ha
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hr ha), Real.sign_of_neg ha]
  · rw [Real.sign_of_pos (mul_pos hr ha), Real.sign_of_pos ha]

variable [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X]
    {e : Module.Basis (Fin (2*(Module.finrank ℂ V))) ℝ V}

/-- Positive forms on the same complex fibers are interchangeable in
all chart and partition independence theorems. -/
theorem sameOrientation_of_fibers (A : FiberAtlas f e O)
    (hR : ∀ s, Subfibrations.Hermitian (baseComplex V (Y s))
      (Subfibrations.pullTwo V (F s).incl R)) :
    A.SameOrientation R := by
  intro s i t ht hy
  let P := A.atlas s
  let c := (P.patch i).chart
  let L := (D (B × V) (B × V) c.symm t).comp (ContinuousLinearMap.inr ℝ B V)
  have hinj : Function.Injective L := by
    have left (v : V) : D (B × V) (B × V) c (c.symm t) (L v) = (0,v) := by
      have h := MetricTensor.forward_chartInverse c (P.forward i) (P.inverse i)
        (c.symm t) (c.map_target ht) (0,v)
      rw [MetricTensor.chartInverse,c.right_inv ht] at h
      exact h
    intro v w he
    have h := left v
    rw [he,left] at h
    exact (congrArg Prod.snd h).symm
  have hver (j : Fin (2*(Module.finrank ℂ V))) : D (B × V) B f (c.symm t) (L (e j)) = 0 :=
    (P.inverse_projects_D hf (A.inverse s) i ht hy (0,e j)).trans (map_zero _)
  have hc (T : Subfibrations.TwoForm (B × V) X) :
      P.verticalCoeff e T i t = exteriorPower (Module.finrank ℂ V) (val T (c.symm t)) (L ∘ e) := by
    exact DFunLike.congr_fun (exteriorPower_comp (Module.finrank ℂ V) (val T (c.symm t))
      (D (B × V) (B × V) c.symm t)) (fun j => (0,e j))
  change Real.sign (P.verticalCoeff e R i t) = Real.sign (P.verticalCoeff e O i t)
  rw [hc R,hc O]
  exact vertical_sign hf onto F hR _ _ (e.linearIndependent.map' L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)) hver

variable [BorelSpace B] [BorelSpace X] [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] [T2Space S] [CompactSpace S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {α : Subfibrations.TwoForm (B × V) X}

/-- The complex orientation of the given fibers suffices to integrate
the powers of any smooth real two-form. -/
def fiberPowers (hO : Subfibrations.SmoothTwo O) (hα : Subfibrations.SmoothTwo α) :=
  powers (k := (Module.finrank ℂ V)) (by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex])
    hf onto hO (vertical_power_ne hf onto F) hα

/-- Neither the fiber volume nor the raw form depends on which
Hermitian form is used to orient the same complex fibers. -/
theorem fiberPowers_eq (G : ∀ s, FiberSlice V (Y s) f s R)
    (hsame : ∀ s, (G s).incl = (F s).incl)
    (hO : Subfibrations.SmoothTwo O) (hR : Subfibrations.SmoothTwo R)
    (hα : Subfibrations.SmoothTwo α) :
    fiberPowers hf onto F hO hα = fiberPowers hf onto G hR hα := by
  obtain ⟨A⟩ := exists_atlas hf onto hO (vertical_power_ne hf onto F) (realReference V)
  obtain ⟨A'⟩ := exists_atlas hf onto hR (vertical_power_ne hf onto G) (realReference V)
  have hor : A.SameOrientation R := by
    refine sameOrientation_of_fibers hf onto F A ?_
    intro s
    rw [← hsame s]
    exact (G s).positive
  unfold fiberPowers
  rw [powers_eq _ _ _ _ _ _ A,powers_eq _ _ _ _ _ _ A']
  exact Prod.ext (A.volume_eq_of_orientation A' hor hα) (A.raw_eq_of_orientation A' hor hα)

end NonlinearBKNMorphism.Bochner.FiberAtlas

