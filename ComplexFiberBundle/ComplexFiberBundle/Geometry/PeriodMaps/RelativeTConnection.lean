import ComplexFiberBundle.Geometry.PeriodMaps.ZeroHiggsCocycle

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

/-- A holomorphic parameter on the base. This includes the coordinate
on a product with the parameter line. -/
def Parameter (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (V : Opens S) (t : S → ℂ) : Prop :=
  ∀ s ∈ V, analyticGerms E s ↑t

/-- In line frames with transitions exp(2πi aᵢⱼ), the operator is
t d + 2πi αᵢ. The coefficients below use this normalization. -/
def Compatible (t : S → ℂ) (a : Logarithms hf V) (α : LocalForms hf a) : Prop :=
  ∀ i j x (c : Projection D E f x) z, z ∈ preOpen hf.continuous V →
    z ∈ a.patch i → z ∈ a.patch j → z ∈ c.c.source →
    (α j).coeff x c z - (α i).coeff x c z = t (f z) * c.deriv (a.val i j) z

/-- A change of logarithmic frame, allowing restriction to a finer cover. -/
structure Gauge (t : S → ℂ) (a : Logarithms hf V) (α : LocalForms hf a)
    (a' : Logarithms hf V) (α' : LocalForms hf a') where
  r : a'.I → a.I
  sub : ∀ i, a'.patch i ≤ a.patch (r i)
  b : a'.I → X → ℂ
  hol : ∀ i z, z ∈ preOpen hf.continuous V → z ∈ a'.patch i → b i ∈ oxCoeff D X z
  jump : ∀ i j z, z ∈ preOpen hf.continuous V → z ∈ a'.patch i → z ∈ a'.patch j →
    a'.val i j z = a.val (r i) (r j) z + (b j z - b i z)
  form : ∀ i x (c : Projection D E f x) z, z ∈ preOpen hf.continuous V →
    z ∈ a'.patch i → z ∈ c.c.source →
    (α' i).coeff x c z = (α (r i)).coeff x c z + t (f z) * c.deriv (b i) z

abbrev BasicCocycle (V : Opens S) :=
  Cech.Cocycle (basic E f) (preOpen hf.continuous V)

/-- A primitive on a refinement of each line frame. The resulting
cocycle lies in f⁻¹Oₛ even along the divisor where t vanishes. -/
structure Resolves (t : S → ℂ) (a : Logarithms hf V) (α : LocalForms hf a)
    (c : BasicCocycle hf V) where
  r : c.I → a.I
  sub : ∀ i, c.patch i ≤ a.patch (r i)
  h : c.I → X → ℂ
  hol : ∀ i z, z ∈ preOpen hf.continuous V → z ∈ c.patch i → h i ∈ oxCoeff D X z
  dh : ∀ i x (d : Projection D E f x) z, z ∈ preOpen hf.continuous V →
    z ∈ c.patch i → z ∈ d.c.source → d.deriv (h i) z = (α (r i)).coeff x d z
  val : ∀ i j z, z ∈ preOpen hf.continuous V → z ∈ c.patch i → z ∈ c.patch j →
    c.val i j z = t (f z) * a.val (r i) (r j) z - (h j z - h i z)

variable {t : S → ℂ} {a a' : Logarithms hf V} {α : LocalForms hf a}
    {α' : LocalForms hf a'}

theorem compatible_zero :
    Compatible hf 0 a α ↔ Agree hf a α := by
  simp only [Compatible,Agree,Pi.zero_apply,zero_mul,sub_eq_zero]
  exact ⟨fun h i j x c z hz hi hj hc => (h i j x c z hz hi hj hc).symm,
    fun h i j x c z hz hi hj hc => (h i j x c z hz hi hj hc).symm⟩

theorem mul_mem {u v : X → ℂ} {z : X} (hu : u ∈ oxCoeff D X z)
    (hv : v ∈ oxCoeff D X z) : u * v ∈ oxCoeff D X z := by
  change ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (u * v) y
  filter_upwards [hu,hv] with y hy hy'
  exact hy.mul hy'

theorem param_mem (ht : Parameter E V t) {z : X} (hz : z ∈ preOpen hf.continuous V) :
    t ∘ f ∈ oxCoeff D X z :=
  analyticToOx E D hf z _ ⟨t,ht _ hz,Eventually.of_forall (fun _ => rfl)⟩

theorem deriv_mul {u v : X → ℂ} {x z : X} (d : Projection D E f x) (hd : z ∈ d.c.source)
    (hu : u ∈ oxCoeff D X z) (hv : v ∈ oxCoeff D X z) :
    d.deriv (u * v) z = u z * d.deriv v z + v z * d.deriv u z := by
  have h := ((analyticGerms_iff D z u).mp ((oxCoeff_iff D z u).mp hu)).self_of_nhds
  have h' := ((analyticGerms_iff D z v).mp ((oxCoeff_iff D z v).mp hv)).self_of_nhds
  change fderiv ℂ ((u ∘ d.c.symm) * (v ∘ d.c.symm)) (d.c z) (0,1) = _
  rw [fderiv_mul (d.coord_diff hd (h.mdifferentiableAt (by simp)))
    (d.coord_diff hd (h'.mdifferentiableAt (by simp)))]
  simp only [add_apply, smul_apply,
    Function.comp_apply, d.c.left_inv hd]
  rfl

theorem deriv_sub {u v : X → ℂ} {x z : X} (d : Projection D E f x) (hd : z ∈ d.c.source)
    (hu : u ∈ oxCoeff D X z) (hv : v ∈ oxCoeff D X z) :
    d.deriv (u - v) z = d.deriv u z - d.deriv v z :=
  (d.deriv_sub_of_mem hd ((oxCoeff_iff D z _).mp hu)
    ((oxCoeff_iff D z _).mp hv)).eq_of_nhds

theorem deriv_add {u v : X → ℂ} {x z : X} (d : Projection D E f x) (hd : z ∈ d.c.source)
    (hu : u ∈ oxCoeff D X z) (hv : v ∈ oxCoeff D X z) :
    d.deriv (u + v) z = d.deriv u z + d.deriv v z := by
  have e := deriv_sub d hd ((oxCoeff D X z).add_mem hu hv) hv
  rw [add_sub_cancel_right] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
theorem deriv_param_mul (ht : Parameter E V t) {u : X → ℂ} {x z : X}
    (d : Projection D E f x) (hd : z ∈ d.c.source)
    (hz : z ∈ preOpen hf.continuous V) (hu : u ∈ oxCoeff D X z) :
    d.deriv ((t ∘ f) * u) z = t (f z) * d.deriv u z := by
  have h := param_mem hf ht hz
  have e : d.deriv (t ∘ f) =ᶠ[𝓝 z] 0 :=
    (d.deriv_kernel_of_mem hd ((oxCoeff_iff D z _).mp h)).mpr
      ⟨t,ht _ hz,Eventually.of_forall (fun _ => rfl)⟩
  rw [deriv_mul d hd h hu,e.eq_of_nhds,Pi.zero_apply,mul_zero,add_zero]
  rfl

include hf surj dim in
theorem basic_of_zero {z : X} {u : X → ℂ} (hu : u ∈ oxCoeff D X z)
    (hd : ∀ᶠ y in 𝓝 z, ∀ x (d : Projection D E f x), y ∈ d.c.source → d.deriv u y = 0) :
    u ∈ basic E f z := by
  obtain ⟨d⟩ := Projection.exists_chart hf (surj z) dim
  apply (d.deriv_kernel_of_mem d.mem ((oxCoeff_iff D z _).mp hu)).mp
  filter_upwards [hd,d.c.open_source.eventually_mem d.mem] with y hy hy'
  exact hy z d hy'

include surj dim in
/-- Every t-connection has a relative flat cocycle after refining
the frame cover, without making any choice of log on the entire base. -/
theorem resolve (ht : Parameter E V t) (e : Compatible hf t a α) :
    ∃ c : BasicCocycle hf V, Nonempty (Resolves hf t a α c) := by
  classical
  let U := preOpen hf.continuous V
  let r (z : U) := pick a z.val z.property
  have hr (z : U) : z.val ∈ a.patch (r z) := pick_mem a z.val z.property
  have localP (z : U) : ∃ (v : X → ℂ) (W : Opens X), z.val ∈ W ∧
      W ≤ a.patch (r z) ∧ ∀ y ∈ W, v ∈ oxCoeff D X y ∧
      ∀ x (d : Projection D E f x), y ∈ d.c.source →
        d.deriv v y = (α (r z)).coeff x d y := by
    obtain ⟨v,hv⟩ := has_primitive hf surj dim (α (r z)) (z := z.val) ⟨z.property,hr z⟩
    obtain ⟨w,hw,ho,hm⟩ := mem_nhds_iff.mp
      (hv.and ((a.patch (r z)).isOpen.eventually_mem (hr z)))
    exact ⟨v,⟨w,ho⟩,hm,fun _ h => (hw h).2, fun _ h => (hw h).1⟩
  choose h W hw sub dh using localP
  let val (i j : U) := (t ∘ f) * a.val (r i) (r j) - (h j - h i)
  have reg (i j : U) (z : X) (hz : z ∈ U) (hi : z ∈ W i) (hj : z ∈ W j) :
      val i j ∈ basic E f z := by
    have m := a.reg (r i) (r j) z hz (sub i hi) (sub j hj)
    apply basic_of_zero hf surj dim (u := val i j)
      ((oxCoeff D X z).sub_mem (mul_mem (param_mem hf ht hz) m)
        ((oxCoeff D X z).sub_mem (dh j z hj).1 (dh i z hi).1))
    filter_upwards [U.isOpen.eventually_mem hz,(W i).isOpen.eventually_mem hi,
      (W j).isOpen.eventually_mem hj] with y hy yi yj x d hd
    have m' := a.reg (r i) (r j) y hy (sub i yi) (sub j yj)
    have p := dh i y yi
    have q := dh j y yj
    unfold val
    rw [deriv_sub d hd (mul_mem (param_mem hf ht hy) m') ((oxCoeff D X y).sub_mem q.1 p.1),
      deriv_param_mul hf ht d hd hy m',deriv_sub d hd q.1 p.1,q.2 x d hd,p.2 x d hd,
      e (r i) (r j) x d y hy (sub i yi) (sub j yj) hd, sub_self]
  let c : BasicCocycle hf V :=
    { I := U
      patch := W
      cover := fun z hz => ⟨⟨z,hz⟩,hw ⟨z,hz⟩⟩
      val := val
      reg := reg
      cycle := by
        intro i j k z hz hi hj hk
        have cyc := a.cycle (r i) (r j) (r k) z hz (sub i hi) (sub j hj) (sub k hk)
        simp only [val,Pi.sub_apply,Pi.mul_apply,← cyc]
        ring }
  exact ⟨c,⟨⟨r,sub,h,fun i z _ hi => (dh i z hi).1,
    fun i x d z _ hi => (dh i z hi).2 x d,fun _ _ _ _ _ _ => rfl⟩⟩⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
