import NonlinearBKNMorphism.Geometry.HodgeVariation.PeriodMarkingComparison
open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {x : X}

def realPeriodSpace (x : X) : Submodule ℝ (Path x x → ℝ) where
  carrier := {χ | Period x χ}
  zero_mem' := by
    constructor
    · intros; rfl
    · intro p q; exact (zero_add _).symm
  add_mem' := by
    intro u v hu hv
    constructor
    · intro p q h
      exact congrArg₂ (· + ·) (hu.1 _ _ h) (hv.1 _ _ h)
    · intro p q
      change u _ + v _ = u p + v p + (u q + v q)
      rw [hu.2,hv.2]
      ring
  smul_mem' := by
    intro r u hu
    constructor
    · intro p q h
      exact congrArg (r * ·) (hu.1 _ _ h)
    · intro p q
      change r * u _ = r * u p + r * u q
      rw [hu.2,mul_add]

theorem independentRealizations (v : Fin 3 → Path x x → ℝ)
    (hv : ∀ i, ∃ α, Realizes α (v i))
    (indep : ∀ i j k : Fin 3, i ≠ j → i ≠ k → ∀ s t : ℝ,
      ¬ ∀ p, v i p = s * v j p + t * v k p) :
    GeometricGenusAtLeastTwo X := by
  by_contra h
  let i : Fin 3 := 0
  let j : Fin 3 := 1
  let k : Fin 3 := 2
  have ij : i ≠ j := by decide
  have ik : i ≠ k := by decide
  have jk : j ≠ k := by decide
  obtain ⟨α,ha⟩ := hv i
  obtain ⟨β,hb⟩ := hv j
  obtain ⟨γ,hc⟩ := hv k
  have hn : ∃ y, α y y ≠ 0 := by
    by_contra! hz
    exact indep i j k ij ik 0 0 (hb.relation hc ha 0 0 (fun y => by simp [hz]))
  obtain ⟨b,eb⟩ := proportional_of_genus h ha.1 hb.1 hn
  obtain ⟨c,ec⟩ := proportional_of_genus h ha.1 hc.1 hn
  have nb : b.im ≠ 0 := by
    intro h0
    have h' : (b.re : ℂ) = b := by apply Complex.ext <;> simp [h0]
    exact indep j i k ij.symm jk b.re 0 (ha.relation hc hb b.re 0
      (fun y => by rw [eb,h']; simp))
  let t := c.im / b.im
  let s := c.re - t * b.re
  have eq : c = s + (t:ℂ) * b := by
    apply Complex.ext
    · simp [s]
    · simp [t,div_mul_cancel₀ _ nb]
  apply indep k i j ik.symm jk.symm s t
  apply ha.relation hb hc
  intro y
  rw [ec,eb,eq]
  ring

theorem threeInKernel {g : ℕ} (h2 : 2 ≤ g)
    (v : Fin (2*g) → ↥(realPeriodSpace x))
    (hu : ∀ χ : Path x x → ℝ, Period x χ →
      ∃! c : Fin (2*g) → ℝ, ∀ p, χ p = ∑ i, c i * (v i).val p)
    (d : ↥(realPeriodSpace x) →ₗ[ℝ] ℝ) :
    ∃ u : Fin 3 → ↥(realPeriodSpace x), (∀ i, d (u i) = 0) ∧
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → ∀ s t : ℝ,
        ¬ ∀ p, (u i).val p = s * (u j).val p + t * (u k).val p := by
  let e := Fin.castLE (show 4 ≤ 2*g by omega)
  have he : Function.Injective e := Fin.castLE_injective _
  have ex : ∃ l : Fin 4, ∀ i : Fin 4, ∃ r : ℝ, d (v (e i)) = r * d (v (e l)) := by
    by_cases h : ∃ l : Fin 4, d (v (e l)) ≠ 0
    · obtain ⟨l,hl⟩ := h
      exact ⟨l,fun i => ⟨d (v (e i)) / d (v (e l)), (div_mul_cancel₀ _ hl).symm⟩⟩
    · push Not at h
      exact ⟨0,fun i => ⟨0,by rw [h i,zero_mul]⟩⟩
  obtain ⟨l,hl⟩ := ex
  let a := fun i : Fin 3 => e (l.succAbove i)
  have ha : Function.Injective a := he.comp (Fin.succAbove_right_injective (p:=l))
  have hne (i : Fin 3) : a i ≠ e l := he.ne (Fin.succAbove_ne _ _)
  choose r hr using fun i : Fin 3 => hl (l.succAbove i)
  let u := fun i : Fin 3 => v (a i) - r i • v (e l)
  refine ⟨u,?_,?_⟩
  · intro i
    dsimp only [u]
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (hr i)
  · intro i j k hij hik s t h
    have rel (p) : (v (a i)).val p = s * (v (a j)).val p + t * (v (a k)).val p +
        (r i - s * r j - t * r k) * (v (e l)).val p := by
      have eq := h p
      change (v (a i)).val p - r i * (v (e l)).val p =
        s * ((v (a j)).val p - r j * (v (e l)).val p) +
        t * ((v (a k)).val p - r k * (v (e l)).val p) at eq
      rw [sub_eq_iff_eq_add.mp eq]
      ring
    let b := fun m => if m = a i then (1:ℝ) else 0
    let c := fun m => (if m = a j then s else 0) + (if m = a k then t else 0)
      + (if m = e l then r i - s * r j - t * r k else 0)
    have hb (p) : (v (a i)).val p = ∑ m, b m * (v m).val p := by simp [b,ite_mul]
    have hc (p) : (v (a i)).val p = ∑ m, c m * (v m).val p := by
      rw [rel p]
      simp [c,add_mul,ite_mul,Finset.sum_add_distrib]
    have h := congrFun ((hu _ (v (a i)).property).unique hb hc) (a i)
    simp [b,c,ha.ne hij,ha.ne hik,hne i] at h

theorem analyticGenusOfRealizedKernel {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    (d : ↥(realPeriodSpace x) →ₗ[ℝ] ℝ)
    (hd : ∀ χ, d χ = 0 → ∃ ω, Realizes ω χ.val) : GeometricGenusAtLeastTwo X := by
  obtain ⟨v,hv,hu⟩ := hg.2 x
  let w : Fin (2*g) → ↥(realPeriodSpace x) := fun i => ⟨v i,hv i⟩
  obtain ⟨u,h₁,h₂⟩ := threeInKernel h2 w hu d
  exact independentRealizations (fun i => (u i).val) (fun i => hd _ (h₁ i)) h₂

def liftable (g : I → I → ℂ) (t : I) : Prop :=
  ∃ H : I → ℂ, ∀ s ≤ t, ∀ᶠ r in 𝓝 s, H r - H s = g s r - g s s

theorem extendLift {g : I → I → ℂ} {a b : I} (ha : liftable g a)
    (f : I → ℂ)
    (he : ∀ s, a ≤ s → s ≤ b → ∀ᶠ r in 𝓝 s, f r - f s = g s r - g s s) :
    liftable g b := by
  obtain ⟨H,hH⟩ := ha
  by_cases h : b ≤ a
  · exact ⟨H,fun s hs => hH s (hs.trans h)⟩
  let J := fun r => if r ≤ a then H r else H a + (f r - f a)
  have before (s : I) (hs : s ≤ a) : ∀ᶠ r in 𝓝 s, J r = H r := by
    rcases hs.eq_or_lt with rfl | lt
    · filter_upwards [hH s le_rfl,he s le_rfl (le_of_not_ge h)] with r hr h'
      dsimp only [J]
      rw [h' , ← hr,add_sub_cancel]
      simp
    · filter_upwards [Iio_mem_nhds lt] with r hr
      exact if_pos (le_of_lt hr)
  refine ⟨J,?_⟩
  intro s hs
  by_cases hsa : s ≤ a
  · filter_upwards [before s hsa,hH s hsa] with r hr h'
    rw [hr,(before s hsa).self_of_nhds,h']
  · filter_upwards [Ioi_mem_nhds (lt_of_not_ge hsa),he s (le_of_not_ge hsa) hs] with r hr h'
    dsimp only [J]
    rw [if_neg (not_le_of_gt hr),if_neg hsa,← h']
    ring

theorem develop (g : I → I → ℂ)
    (he : ∀ t, ∀ᶠ s in 𝓝 t, ∀ᶠ r in 𝓝 s, g t r - g t s = g s r - g s s) :
    ∃ H : I → ℂ, ∀ s, ∀ᶠ r in 𝓝 s, H r - H s = g s r - g s s := by
  have hl : IsLocallyConstant (liftable g) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨b,c,ht,hu,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (he t)
    filter_upwards [hu] with v hv
    apply propext
    exact ⟨fun h => extendLift h (g t) (fun s hs hs' =>
      hsub (Set.ordConnected_Icc.out hv ht ⟨hs,hs'⟩)),
      fun h => extendLift h (g t) (fun s hs hs' =>
      hsub (Set.ordConnected_Icc.out ht hv ⟨hs,hs'⟩))⟩
  have h : liftable g 0 := by
    refine ⟨g 0,?_⟩
    intro s hs
    rw [show s = 0 from le_antisymm hs (unitInterval.nonneg s)]
    exact Eventually.of_forall (fun _ => rfl)
  obtain ⟨H,hH⟩ := (show liftable g 1 from hl.apply_eq_of_preconnectedSpace 0 1 ▸ h)
  exact ⟨H,fun s => hH s (unitInterval.le_one s)⟩

def IsPrimitiveAtlas (F : X → X → ℂ) : Prop :=
  (∀ y : X, AnalyticAt ℂ (F y ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)) ∧
  ∀ y, ∀ᶠ z in 𝓝 y, ∀ᶠ w in 𝓝 z, F y w - F y z = F z w - F z z

def differentialOf (F : X → X → ℂ) (i y : X) : ℂ :=
  deriv (F y ∘ (chartAt ℂ i).symm) (chartAt ℂ i y)

theorem primitiveInChart (h : ComplexAtlas X) {f : X → ℂ} {i y : X}
    (hf : AnalyticAt ℂ (f ∘ (chartAt ℂ y).symm) (chartAt ℂ y y))
    (hi : y ∈ (chartAt ℂ i).source) :
    AnalyticAt ℂ (f ∘ (chartAt ℂ i).symm) (chartAt ℂ i y) := by
  let e := chartAt ℂ i
  let v := chartAt ℂ y
  have hv : y ∈ v.source := mem_chart_source ℂ y
  have h' : AnalyticAt ℂ (f ∘ v.symm) ((v ∘ e.symm) (e y)) := by
    simp only [Function.comp_apply,e.left_inv hi]
    exact hf
  apply (h'.comp (h i y y hi hv)).congr
  have he : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hi] using (e.continuousAt_symm (e.map_source hi)).tendsto
  filter_upwards [he.eventually (v.open_source.mem_nhds hv)] with w hw
  change f (v.symm (v (e.symm w))) = f (e.symm w)
  rw [v.left_inv hw]

theorem IsPrimitiveAtlas.localDeriv (h : ComplexAtlas X) {F : X → X → ℂ}
    (hf : IsPrimitiveAtlas F) {i y : X} (hi : y ∈ (chartAt ℂ i).source) :
    ∀ᶠ z in 𝓝 (chartAt ℂ i y), HasDerivAt (F y ∘ (chartAt ℂ i).symm)
      (differentialOf F i ((chartAt ℂ i).symm z)) z := by
  let e := chartAt ℂ i
  have he : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hi] using (e.continuousAt_symm (e.map_source hi)).tendsto
  filter_upwards [he.eventually (hf.2 y),e.open_target.mem_nhds (e.map_source hi)] with z hz ht
  let a := e.symm z
  have ha := e.map_target ht
  have an := primitiveInChart h (hf.1 a) ha
  rw [show chartAt ℂ i (e.symm z) = z from e.right_inv ht] at an
  have eq : F y ∘ e.symm =ᶠ[𝓝 z] fun w => (F a ∘ e.symm) w + (F y a - F a a) := by
    filter_upwards [(e.continuousAt_symm ht).eventually hz] with w hw
    dsimp only [Function.comp_apply,a]
    rw [sub_eq_iff_eq_add.mp hw]
    ring
  change HasDerivAt (F y ∘ e.symm) (deriv (F a ∘ e.symm) (e (e.symm z))) z
  rw [e.right_inv ht,eq.hasDerivAt_iff]
  exact an.differentiableAt.hasDerivAt.add_const _

theorem IsPrimitiveAtlas.isHolomorphic (h : ComplexAtlas X) {F : X → X → ℂ}
    (hf : IsPrimitiveAtlas F) : IsHolomorphicDifferential (differentialOf F) := by
  constructor
  · intro i y hi
    apply (primitiveInChart h (hf.1 y) hi).deriv.congr
    filter_upwards [hf.localDeriv h hi] with z hz
    exact hz.deriv
  · intro i j y hi hj
    let e := chartAt ℂ i
    let v := chartAt ℂ j
    have hj' := primitiveInChart h (hf.1 y) hj
    have hh : HasDerivAt (F y ∘ v.symm) (differentialOf F j y) ((v ∘ e.symm) (e y)) := by
      simp only [Function.comp_apply,e.left_inv hi]
      exact hj'.differentiableAt.hasDerivAt
    have hc := hh.comp (e y) (h i j y hi hj).differentiableAt.hasDerivAt
    have he : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      simpa only [e.left_inv hi] using (e.continuousAt_symm (e.map_source hi)).tendsto
    have eq : (F y ∘ v.symm) ∘ (v ∘ e.symm) =ᶠ[𝓝 (e y)] F y ∘ e.symm := by
      filter_upwards [he.eventually (v.open_source.mem_nhds hj)] with w hw
      change F y (v.symm (v (e.symm w))) = F y (e.symm w)
      rw [v.left_inv hw]
    exact (eq.hasDerivAt_iff.mp hc).deriv.symm

theorem IsPrimitiveAtlas.realizes (h : ComplexAtlas X) {F : X → X → ℂ}
    (hf : IsPrimitiveAtlas F) {v : Path x x → ℝ}
    (hv : ∀ p : Path x x, ∃ r : I → ℝ, r 1 - r 0 = v p ∧
      ∀ t, ∀ᶠ s in 𝓝 t, r s - r t = (F (p t) (p s) - F (p t) (p t)).re) :
    Realizes (differentialOf F) v := by
  refine ⟨hf.isHolomorphic h,?_⟩
  intro p
  obtain ⟨r,hr,he⟩ := hv p
  let g := fun (t s : I) => F (p t) (p s)
  have hl (t : I) : ∀ᶠ s in 𝓝 t, ∀ᶠ u in 𝓝 s, g t u - g t s = g s u - g s s := by
    filter_upwards [(p.continuous.tendsto t).eventually (hf.2 (p t))] with s hs
    exact (p.continuous.tendsto s).eventually hs
  obtain ⟨H,hH⟩ := develop g hl
  have hc : IsLocallyConstant (fun t => (H t).re - r t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [hH t, he t] with s hs hs'
    have e : (H s).re - (H t).re = r s - r t := by
      rw [← Complex.sub_re,hs,hs']
    exact sub_eq_sub_iff_sub_eq_sub.mpr e
  refine ⟨H,?_,?_⟩
  · rw [Complex.sub_re,← hr]
    exact sub_eq_sub_iff_sub_eq_sub.mpr (hc.apply_eq_of_preconnectedSpace 1 0)
  intro t
  let e := chartAt ℂ (p t)
  have ht : p t ∈ e.source := mem_chart_source ℂ (p t)
  refine ⟨fun z => (F (p t) ∘ e.symm) z + (H t - g t t),?_,?_⟩
  · filter_upwards [hf.localDeriv h ht] with z hz
    exact hz.add_const _
  · filter_upwards [hH t,(p.continuous.tendsto t).eventually (e.open_source.mem_nhds ht)] with u hu hu'
    change H u = F (p t) (e.symm (e (p u))) + (H t - g t t)
    rw [e.left_inv hu',sub_eq_iff_eq_add.mp hu]
    dsimp only [g]
    ring

/-- Harmonic local potentials compatible by constant shifts admit a
well-defined complex differential. The complex primitive increments
are forced by the real increments, by the open mapping theorem. -/
theorem realCompatibility (h : ComplexAtlas X) {F : X → X → ℂ}
    (hf : ∀ y : X, AnalyticAt ℂ (F y ∘ (chartAt ℂ y).symm) (chartAt ℂ y y))
    (hc : ∀ y, ∀ᶠ z in 𝓝 y, ∀ᶠ w in 𝓝 z,
      (F y w - F y z).re = (F z w - F z z).re) : IsPrimitiveAtlas F := by
  refine ⟨hf,?_⟩
  intro y
  let e := chartAt ℂ y
  have hy : y ∈ e.source := mem_chart_source ℂ y
  filter_upwards [hc y,e.open_source.mem_nhds hy,
    (e.continuousAt hy).eventually (hf y).eventually_analyticAt] with z hz hs han
  let U := fun w => F y (e.symm w) - F z (e.symm w)
  have hu : AnalyticAt ℂ U (e z) := han.sub (primitiveInChart h (hf z) hs)
  have he : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    simpa only [e.left_inv hs] using (e.continuousAt_symm (e.map_source hs)).tendsto
  obtain hst|ho := hu.eventually_constant_or_nhds_le_map_nhds
  · filter_upwards [e.open_source.mem_nhds hs,(e.continuousAt hs).eventually hst] with w hw h'
    dsimp only [U] at h'
    rw [e.left_inv hs,e.left_inv hw] at h'
    exact sub_eq_sub_iff_sub_eq_sub.mpr h'
  · have hle : ∀ᶠ w in 𝓝 (U (e z)), w.re ≤ (U (e z)).re := by
      apply Filter.Eventually.filter_mono ho
      rw [eventually_map]
      filter_upwards [he.eventually hz] with w hw
      dsimp only [U]
      rw [e.left_inv hs,Complex.sub_re,Complex.sub_re]
      rw [Complex.sub_re,Complex.sub_re] at hw
      exact (sub_eq_sub_iff_sub_eq_sub.mp hw).le
    let q := fun t : ℝ => U (e z) + t
    have hq : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (U (e z))) := by
      have hq' : Continuous q := continuous_const.add Complex.continuous_ofReal
      simpa [q] using (hq'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨t,ht,ht0⟩ := ((hq.eventually hle).and
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
    simp [q,ht0.not_ge] at ht

/-- Real germs differing by locally constant functions, with prescribed
real increments on every continuous loop. -/
def CarriesRealPeriod (V : X → X → ℝ) (χ : Path x x → ℝ) : Prop :=
  (∀ y, ∀ᶠ z in 𝓝 y, ∀ᶠ w in 𝓝 z, V y w - V y z = V z w - V z z) ∧
  ∀ p : Path x x, ∃ r : I → ℝ, r 1 - r 0 = χ p ∧
    ∀ t, ∀ᶠ s in 𝓝 t, r s - r t = V (p t) (p s) - V (p t) (p t)

def LocallyHarmonic (V : X → X → ℝ) : Prop :=
  ∀ y : X, ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ y y) ∧
    ∀ᶠ z in 𝓝 y, V y z = (f (chartAt ℂ y z)).re

theorem CarriesRealPeriod.realizes (h : ComplexAtlas X) {V : X → X → ℝ}
    {χ : Path x x → ℝ} (hv : CarriesRealPeriod V χ) (hh : LocallyHarmonic V) :
    ∃ ω, Realizes ω χ := by
  choose f hf he using hh
  let F : X → X → ℂ := fun y => f y ∘ (chartAt ℂ y)
  have ha (y : X) : AnalyticAt ℂ (F y ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) := by
    let e := chartAt ℂ y
    apply (hf y).congr
    filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ y))] with z hz
    change f y z = f y (e (e.symm z))
    rw [e.right_inv hz]
  have hz (y) : ∀ᶠ z in 𝓝 y, V y z = (F y z).re := he y
  have hc : IsPrimitiveAtlas F := by
    apply realCompatibility h ha
    intro y
    filter_upwards [hv.1 y,(hz y).eventually_nhds] with z hvz hy'
    filter_upwards [hvz,hy',hz z] with w h' hw hw'
    rw [Complex.sub_re,Complex.sub_re,← hw,← hw',← hy'.self_of_nhds,← (hz z).self_of_nhds]
    exact h'
  refine ⟨_, hc.realizes h ?_⟩
  intro p
  obtain ⟨r,hr,hr'⟩ := hv.2 p
  refine ⟨r,hr,?_⟩
  intro t
  filter_upwards [hr' t,(p.continuous.tendsto t).eventually (hz (p t))] with s hs he'
  rw [Complex.sub_re,← he',← (hz (p t)).self_of_nhds]
  exact hs

theorem CarriesRealPeriod.addSingleValued {V : X → X → ℝ}
    {χ : Path x x → ℝ} (hv : CarriesRealPeriod V χ) (u : X → ℝ) :
    CarriesRealPeriod (fun y z => V y z + u z) χ := by
  constructor
  · intro y
    filter_upwards [hv.1 y] with z hz
    filter_upwards [hz] with w hw
    rw [add_sub_add_comm,add_sub_add_comm (V z w),hw]
  · intro p
    obtain ⟨r,hr,hr'⟩ := hv.2 p
    refine ⟨fun t => r t + u (p t),?_,?_⟩
    · rw [add_sub_add_comm,hr,p.source,p.target,sub_self,add_zero]
    · intro t
      filter_upwards [hr' t] with s hs
      rw [add_sub_add_comm,add_sub_add_comm (V (p t) (p s)),hs]

/-- For the marking argument in Li–Sheng, Theorem 6.32, it is enough
to obtain harmonic potentials for the kernel of *one* real linear
functional on periods. The kernel has at least three independent
periods. A complex line accounts for at most two of them. -/
theorem geometricGenusOfHarmonicCorrections {g : ℕ} (hg : HasGenus X g)
    (h2 : 2 ≤ g) (h : ComplexAtlas X) (d : ↥(realPeriodSpace x) →ₗ[ℝ] ℝ)
    (hc : ∀ χ, d χ = 0 → ∃ V : X → X → ℝ, CarriesRealPeriod V χ.val ∧
      ∃ u : X → ℝ, LocallyHarmonic (fun y z => V y z + u z)) :
    GeometricGenusAtLeastTwo X := by
  apply analyticGenusOfRealizedKernel hg h2 d
  intro χ hχ
  obtain ⟨V,hv,u,hu⟩ := hc χ hχ
  exact (hv.addSingleValued u).realizes h hu

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
