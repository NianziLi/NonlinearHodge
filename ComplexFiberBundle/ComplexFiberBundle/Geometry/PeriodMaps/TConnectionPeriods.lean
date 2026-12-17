import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionGauge

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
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

variable {t : S → ℂ} {a a' : Logarithms hf V} {α : LocalForms hf a}
    {α' : LocalForms hf a'} {c c' : BasicCocycle hf V}

variable (family : SmoothProjectiveCurves f)

theorem parameter_const (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (V : Opens S) (u : ℂ) : Parameter E V (fun _ => u) :=
  fun s _ => (analyticGerms_iff E s _).mpr (Eventually.of_forall fun _ => contMDiffAt_const)

/-- Analytic sections of the Gauss–Manin bundle obtained from a
relative flat cocycle via the actual integral scalar extension. -/
def flatClass (c : BasicCocycle hf V) : flatModule E family V :=
  (flatEquiv E family V).symm (continuousEta hf.continuous (basic E f) V
    (GeometricLeray.comparison (invCoeff_germs f (analyticCoordinates E)) (Cech.cl c)))

def lineClass (a : Logarithms hf V) : oxModule D E hf V :=
  (oxSections E D hf V).symm (continuousEta hf.continuous (oxCoeff D X) V
    (GeometricLeray.comparison (oxCompare D) (Cech.cl a)))

theorem flatClass_eq (h : Cech.cl c = Cech.cl c') :
    flatClass hf family c = flatClass hf family c' := by
  rw [flatClass,flatClass,h]

theorem splitting (P : Resolves hf t a α c) :
    Splits c (fun i => (t ∘ f) * freeLift a (P.r i) - P.h i) := by
  intro i j z hz hi hj
  rw [P.val i j z hz hi hj,
    ← freeLift_diff a (P.r i) (P.r j) z hz (P.sub i hi) (P.sub j hj)]
  simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
  ring

theorem image_code (ht : Parameter E V t) (P : Resolves hf t a α c) :
    let u := GeometricLeray.encode (oxCompare D) a (freeLift a) (freeLift_diff a)
    (analyticToOx E D hf).mapHOne _
      (GeometricLeray.comparison (invCoeff_germs f (analyticCoordinates E)) (Cech.cl c)) =
      clQ (oxGerm.mixCode hf t (fun _ => 0) ht (parameter_const E V 0) u u) := by
  intro u
  rw [comparison_rep _ c _ (splitting hf P), MapsCoeff.mapHOne_clQ]
  apply Quot.sound
  refine ⟨0,?_⟩
  intro z hz
  let i := pick c z hz
  have hi := pick_mem c z hz
  have he := primitive_on_patch (oxCompare D) a (freeLift a) (freeLift_diff a)
    (P.r i) z hz (P.sub i hi)
  have hh := (oxCoeff D X z).add_mem (mul_mem (param_mem hf ht hz) he) (P.hol i z hz hi)
  change mixFn f t (fun _ => (0:ℂ)) (selected a (freeLift a) z) (selected a (freeLift a) z) -
    selected c (fun j => (t ∘ f) * freeLift a (P.r j) - P.h j) z - 0 ∈ oxCoeff D X z
  rw [selected_on c _ z hz,sub_zero]
  convert hh using 1
  funext y
  simp only [mixFn,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Function.comp_apply,i]
  ring

/-- The exact equation p(c) = t [a] on every analytic stalk. -/
theorem image_flatClass (ht : Parameter E V t) (P : Resolves hf t a α c) (s : V) :
    (hodgeLinear D E family hf V (flatClass hf family c)).val s =
      (⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) • (lineClass hf a).val s := by
  let u := GeometricLeray.encode (oxCompare D) a (freeLift a) (freeLift_diff a)
  let v := oxGerm.mixCode hf t (fun _ => 0) ht (parameter_const E V 0) u u
  let L := lineClass hf a
  have hL : L.val s = openGerm hf.continuous _ V (clQ u) s.property :=
    congrArg (fun l => l.val s) ((oxSections E D hf V).apply_symm_apply
      (continuousEta hf.continuous (oxCoeff D X) V (clQ u)))
  have e : oxSections E D hf V (hodgeLinear D E family hf V (flatClass hf family c)) =
      continuousEta hf.continuous _ V (clQ v) := by
    change (analyticToOx E D hf).mapSections hf.continuous V
      (flatEquiv E family V (flatClass hf family c)) = _
    rw [flatClass,Equiv.apply_symm_apply,MapsCoeff.mapSections_eta,
      image_code hf ht P]
  have eq : (hodgeLinear D E family hf V (flatClass hf family c)).val s =
      openGerm hf.continuous _ V (clQ v) s.property :=
    congrArg (fun l => l.val s) e
  rw [← add_zero ((⟨↑t,ht _ s.property⟩ : AnalyticStalk E s.val) • (lineClass hf a).val s),
    ← zero_smul (AnalyticStalk E s.val) (L.val s)]
  apply oxGerm.Comb.value
  exact ⟨V,s.property,t,fun _ => 0,ht,parameter_const E V 0,u,u,v,
    rfl,rfl,hL,hL,eq,fun _ => rfl⟩

theorem zero_splits (P : Resolves hf 0 a α c) : Splits c (fun i => -P.h i) := by
  intro i j z hz hi hj
  rw [P.val i j z hz hi hj]
  simp only [Pi.zero_apply,Pi.neg_apply,zero_mul]
  ring

def negativePrimitives (P : Resolves hf 0 a α c) :
    Primitives D E f (preOpen hf.continuous V) where
  code := GeometricLeray.encode (invCoeff_germs f (analyticCoordinates E)) c _
    (zero_splits hf P)
  reg z hz := by
    change selected c (fun i => -P.h i) z ∈ oxCoeff D X z
    rw [selected_on c _ z hz]
    exact (oxCoeff D X z).neg_mem (P.hol _ z hz (pick_mem c z hz))

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

theorem zero_flatClass (P : Resolves hf 0 a α c) (w : Omega D E f (preOpen hf.continuous V))
    (hw : ∀ i : a.I, Omega.res (V := preOpen hf.continuous V ⊓ a.patch i)
      inf_le_left w = α i) :
    flatClass hf family c = -(inclusion hf family V (periodsEquiv hf family surj dim V w)) := by
  classical
  let p := negativePrimitives hf P
  let u := dRel hf _ (LocalPrimitives.form p)
  have he : flatClass hf family c = periods D E family hf surj dim V u := by
    apply (flatEquiv E family V).injective
    rw [flatClass,Equiv.apply_symm_apply,comparison_rep _ c _ (zero_splits hf P)]
    exact (periods_of_primitives D E family hf surj dim V p).symm
  have h (z : X) (d : Projection D E f z) (hz : f z ∈ V) :
      u.coeff z d z = (-1:ℂ) * w.coeff z d z + 0 * w.coeff z d z := by
    have hz' : z ∈ preOpen hf.continuous V := hz
    let i := pick c z hz'
    have hi := pick_mem c z hz'
    have hm : z ∈ preOpen hf.continuous V ⊓ a.patch (P.r i) := ⟨hz',P.sub _ hi⟩
    change differentiated p z d z = _
    rw [differentiated_apply p d hz' d.mem]
    have he' : p.code.rep z = -P.h i := selected_on c (fun j => -P.h j) z hz'
    rw [he',← zero_sub (P.h i),
      deriv_sub d d.mem (oxCoeff D X z).zero_mem (P.hol i z hz' hi),
      P.dh i z d z hz' hi d.mem,← hw (P.r i)]
    have hd : d.deriv 0 z = 0 := by
      have k := deriv_sub d d.mem (P.hol i z hz' hi) (P.hol i z hz' hi)
      rwa [sub_self,sub_self] at k
    simp only [hd,Omega.res,ite_eq_left hm,neg_one_mul,zero_mul,add_zero,zero_sub]
  rw [he,periodsEquiv_apply]
  apply Subtype.ext
  funext s
  have m := periods_linear D E family hf surj dim V (fun _ => -1) (fun _ => 0)
    (parameter_const E V (-1)) (parameter_const E V 0) w w u h s
  change _ = (-1 : AnalyticStalk E s.val) • _ + (0 : AnalyticStalk E s.val) • _ at m
  let y : AnalyticStalk E s.val ⊗[ℤ] lattice (productsOfCurve family) s.val :=
    (periods D E family hf surj dim V w).val s
  have e' : (-1 : AnalyticStalk E s.val) • y + (0 : AnalyticStalk E s.val) • y = -y := by
    rw [neg_one_smul,zero_smul,add_zero]
  exact m.trans e'

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
