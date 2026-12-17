import ComplexFiberBundle.Geometry.PeriodMaps.IntegralGauge
import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionPeriods

/-! An integral change of logarithm translated into the two actual
stalk coordinates, before taking the quotient by the lattice. -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

variable {t : S → ℂ} {a : Logarithms hf V} {α : LocalForms hf a}
    {c : BasicCocycle hf V}


/-- Combine unrestricted lifts of two Čech cocycles on a common
refinement. Pointwise the patch chosen by the refinement need not be
the patch chosen by either original lifting. -/
private theorem combine_classes {K : Cech.Coeff X ℂ}
    (hK : CompareGerms K K)
    (m : MapsCoeff (invCoeff f integerGerms integerCoordinates) K (Int.castRingHom ℂ).toAddMonoidHom)
    (b : Cech.Cocycle K (preOpen hf.continuous V))
    (n : IntegralCocycle hf V)
    (d : Cech.Cocycle K (preOpen hf.continuous V))
    (r : d.I → b.I) (l : d.I → n.I)
    (hr : ∀ i, d.patch i ≤ b.patch (r i))
    (hl : ∀ i, d.patch i ≤ n.patch (l i))
    (u : S → ℂ)
    (hu : ∀ x ∈ preOpen hf.continuous V, ∀ v ∈ K x, (u ∘ f) * v ∈ K x)
    (hd : ∀ i j z, d.val i j z = b.val (r i) (r j) z + u (f z) * (n.val (l i) (l j) z : ℂ))
    (q : Code K (preOpen hf.continuous V))
    (hq : ∀ z y, q.rep z y = selected b (freeLift b) z y +
      u (f y) * ((selected n (freeLift n) z y : ℤ) : ℂ)) :
    GeometricLeray.comparison hK (Cech.cl d) = clQ q := by
  let w (i : d.I) : X → ℂ := freeLift b (r i) + (u ∘ f) * intFun (freeLift n (l i))
  have hw : Splits d w := by
    intro i j z hz hi hj
    change (freeLift b (r j) z + u (f z) * ((freeLift n (l j) z : ℤ) : ℂ)) -
      (freeLift b (r i) z + u (f z) * ((freeLift n (l i) z : ℤ) : ℂ)) = _
    rw [hd,← freeLift_diff b (r i) (r j) z hz (hr i hi) (hr j hj),
      ← freeLift_diff n (l i) (l j) z hz (hl i hi) (hl j hj),Int.cast_sub]
    ring
  rw [comparison_rep hK d w hw]
  apply Quot.sound
  refine ⟨0,fun z hz => ?_⟩
  let i := pick d z hz
  have hi : z ∈ d.patch i := pick_mem d z hz
  have ha := primitive_on_patch hK b _ (freeLift_diff b) (r i) z hz (hr i hi)
  have hn := primitive_on_patch (invCoeff_germs f integerCoordinates)
    n _ (freeLift_diff n) (l i) z hz (hl i hi)
  have h := (K z).add_mem ha (hu z hz _ (m z _ hn))
  change q.rep z - selected d w z - 0 ∈ K z
  rw [sub_zero,selected_on d w z hz]
  convert h using 1
  funext y
  rw [Pi.sub_apply,hq]
  change _ - (freeLift b (r i) y + u (f y) * ((freeLift n (l i) y : ℤ) : ℂ)) =
    selected b (freeLift b) z y - freeLift b (r i) y +
      u (f y) * ((selected n (freeLift n) z y - freeLift n (l i) y : ℤ) : ℂ)
  rw [Int.cast_sub]
  ring

variable (family : SmoothProjectiveCurves f)

def integerClass (n : IntegralCocycle hf V) : Sections (ZReg (productsOfCurve family)) V :=
  (imageSections (productsOfCurve family) integerGerms_local integerCoordinates V).symm
    (continuousEta hf.continuous _ V
      (GeometricLeray.comparison (invCoeff_germs f integerCoordinates) (Cech.cl n)))

theorem integerClass_val (n : IntegralCocycle hf V) (s : V) :
    (integerClass hf family n).val s =
      openGerm hf.continuous _ V
        (GeometricLeray.comparison (invCoeff_germs f integerCoordinates) (Cech.cl n))
        s.property := rfl

theorem lineClass_plus (a : Logarithms hf V) (n : IntegralCocycle hf V) (s : V) :
    (lineClass hf (logPlus hf a n)).val s =
      (lineClass hf a).val s +
        mapIntToOx E D hf (productsOfCurve family) s.val ((integerClass hf family n).val s) := by
  let b := GeometricLeray.encode (oxCompare D) a _ (freeLift_diff a)
  let w := GeometricLeray.encode (invCoeff_germs f integerCoordinates) n _ (freeLift_diff n)
  let v := (integerToOx D hf.continuous).mapCode w
  have he : GeometricLeray.comparison (oxCompare D) (Cech.cl (logPlus hf a n)) =
      clQ (codeSum b v) := by
    apply combine_classes hf (oxCompare D) (integerToOx D hf.continuous) a n (logPlus hf a n)
      (fun i => i.1) (fun i => i.2) (fun _ _ h => h.1) (fun _ _ h => h.2) (fun _ => 1)
    · intro x hx g hg
      exact mul_mem (param_mem hf (parameter_const E V 1) hx) hg
    · intro i j z
      rw [one_mul]
      rfl
    · intro z y
      rw [one_mul]
      rfl
  have ht (a : Logarithms hf V) : (lineClass hf a).val s =
      openGerm hf.continuous _ V (GeometricLeray.comparison (oxCompare D) (Cech.cl a)) s.property :=
    congrArg (fun l => l.val s) ((oxSections E D hf V).apply_symm_apply
      (continuousEta hf.continuous _ V (GeometricLeray.comparison (oxCompare D) (Cech.cl a))))
  apply (oxAbEquiv E D hf s.val).injective
  rw [map_add,ht,ht,he,integerClass_val]
  exact (abGerm.ofOpen_add (hf := hf.continuous) (clQ b) (clQ v) s.property).symm

local instance holModule (p : Products f) (s : S) :
    Module (AnalyticStalk E s) (holomorphic E p s) :=
  rOneModule p (analytic_local E) (analyticCoordinates E) s

theorem flatClass_plus (ht : Parameter E V t) (c : BasicCocycle hf V)
    (n : IntegralCocycle hf V) (s : V) :
    ((eta_iso E (productsOfCurve family)).onOpen V
      (flatClass hf family (flatPlus hf ht c n))).val s =
    ((eta_iso E (productsOfCurve family)).onOpen V (flatClass hf family c)).val s +
      (⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) •
        coefficient E (productsOfCurve family) s.val ((integerClass hf family n).val s) := by
  let b := GeometricLeray.encode (invCoeff_germs f (analyticCoordinates E)) c _ (freeLift_diff c)
  let w := GeometricLeray.encode (invCoeff_germs f integerCoordinates) n _ (freeLift_diff n)
  let v := (integerToAnalytic E f).mapCode w
  let q := mixRepresentative hf.continuous (analyticCoordinates E) analytic_ring
    (fun _ => 1) t (parameter_const E V 1) ht b v
  have he : GeometricLeray.comparison (invCoeff_germs f (analyticCoordinates E))
      (Cech.cl (flatPlus hf ht c n)) = clQ q := by
    apply combine_classes hf (invCoeff_germs f (analyticCoordinates E))
      (integerToAnalytic E f) c n (flatPlus hf ht c n) (fun i => i.1) (fun i => i.2)
      (fun _ _ h => h.1) (fun _ _ h => h.2) t
    · exact fun _ hx _ hu => basic_param_mul hf ht hx hu
    · exact fun _ _ _ => rfl
    · intro z y
      change 1 * b.rep z y + t (f y) * v.rep z y = _
      rw [one_mul]
      rfl
  have hval (d : BasicCocycle hf V) :
      ((eta_iso E (productsOfCurve family)).onOpen V (flatClass hf family d)).val s =
      openGerm hf.continuous _ V
        (GeometricLeray.comparison (invCoeff_germs f (analyticCoordinates E)) (Cech.cl d))
        s.property :=
    congrArg (fun l => l.val s) ((flatEquiv E family V).apply_symm_apply
      (continuousEta hf.continuous _ V
        (GeometricLeray.comparison (invCoeff_germs f (analyticCoordinates E)) (Cech.cl d))))
  rw [← integerToAnalytic_germ E (productsOfCurve family) s.val ((integerClass hf family n).val s),hval,hval,he,integerClass_val]
  let m : AnalyticStalk E s.val := ⟨↑t,ht _ s.property⟩
  let x : holomorphic E (productsOfCurve family) s.val :=
    openGerm hf.continuous _ V (clQ b) s.property
  let y : holomorphic E (productsOfCurve family) s.val :=
    openGerm hf.continuous _ V (clQ v) s.property
  let z : holomorphic E (productsOfCurve family) s.val :=
    openGerm hf.continuous _ V (clQ q) s.property
  change z = x + m • y
  rw [← one_smul (AnalyticStalk E s.val) x]
  apply (mixed_actual (productsOfCurve family) (analytic_local E) (analyticCoordinates E)
    analytic_ring s.val 1 m x y z).mp
  exact ⟨V,s.property,fun _ => 1,t,parameter_const E V 1,ht,b,v,q,
    rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
