import NonlinearBKNMorphism.Geometry.KahlerFibrations.MaximalPolarizedStabilizer

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- If a proper local homeomorphism to a connected space has
one singleton fiber, it has one sheet everywhere. -/
theorem oneSheet {A B : Type*} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace B] [T2Space B] [ConnectedSpace B]
    (f : A → B) (hp : IsProperMap f) (ho : IsOpenMap f)
    (hi : ∀ a, ∃ S ∈ 𝓝 a, InjOn f S) (a₀ : A)
    (hu : ∀ a, f a = f a₀ → a = a₀) : IsHomeomorph f := by
  let R := {z : A × A | f z.1 = f z.2 ∧ z.1 ≠ z.2}
  let S := {b : B | ∃ a a', f a = b ∧ f a' = b ∧ a ≠ a'}
  have hr : IsClosed R := by
    refine isClosed_of_closure_subset ?_
    rintro ⟨a,b⟩ h
    have eq : f a = f b :=
      closure_minimal (s := R) (fun _ h => h.1)
        (isClosed_eq (hp.continuous.comp continuous_fst) (hp.continuous.comp continuous_snd)) h
    refine ⟨eq,?_⟩
    change a ≠ b
    rintro rfl
    obtain ⟨T,hT,hf⟩ := hi a
    obtain ⟨z,⟨h₁,h₂⟩,hz⟩ := mem_closure_iff_nhds.mp h _ (prod_mem_nhds hT hT)
    exact hz.2 (hf h₁ h₂ hz.1)
  have hs : IsClosed S := by
    have he : S = (fun b => (b,b)) ⁻¹' (Prod.map f f '' R) := by
      ext b
      constructor
      · rintro ⟨a,a',ha,ha',hne⟩
        exact ⟨(a,a'),⟨ha.trans ha'.symm,hne⟩,Prod.ext ha ha'⟩
      · rintro ⟨⟨a,a'⟩,hp',he'⟩
        exact ⟨a,a',congrArg Prod.fst he',congrArg Prod.snd he',hp'.2⟩
    rw [he]
    exact ((hp.prodMap hp).isClosedMap R hr).preimage (continuous_id.prodMk continuous_id)
  have hs' : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨a,a',ha,ha',hne⟩
    obtain ⟨U,V,hU,hV,hu,hv,hdis⟩ := t2_separation hne
    have h1 := (ho U hU).mem_nhds (show b ∈ f '' U from ⟨a,hu,ha⟩)
    have h2 := (ho V hV).mem_nhds (show b ∈ f '' V from ⟨a',hv,ha'⟩)
    filter_upwards [h1,h2] with y hy hy'
    obtain ⟨p,hp',hpy⟩ := hy
    obtain ⟨q,hq,hqy⟩ := hy'
    exact ⟨p,q,hpy,hqy,fun h => Set.disjoint_left.mp hdis hp' (h.symm ▸ hq)⟩
  have hn : f a₀ ∉ S := by
    rintro ⟨p,q,hp',hq,hne⟩
    exact hne ((hu p hp').trans (hu q hq).symm)
  have hno : S = ∅ :=
    (isClopen_iff.mp (show IsClopen S from ⟨hs,hs'⟩)).resolve_right
      fun h => hn (by rw [h]; exact mem_univ _)
  have hfull : range f = univ := by
    have hc : IsClopen (range f) := ⟨hp.isClosedMap.isClosed_range,ho.isOpen_range⟩
    exact (isClopen_iff.mp hc).resolve_left
      fun h => Set.nonempty_iff_ne_empty.mp ⟨f a₀,mem_range_self _⟩ h
  apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
  refine ⟨hp.continuous,hp.isClosedMap,?_,Set.range_eq_univ.mp hfull⟩
  intro x y h
  by_contra hne
  have hS : f y ∈ S := ⟨x,y,h,rfl,hne⟩
  exact Set.notMem_empty _ (hno ▸ hS)

open private expContinuous expMinus differentialFormula leftExp leftExpZero from
  NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    (c : ExpChart G E) (K : Subgroup G) (hK : IsCompact (K : Set G))

local notation "D" => compactLie c K hK

/-- The range computation applies at all points. The rank at the identity
fixes the dimension of the domain. -/
private lemma invertible (hc : IsCompl D (imaginary D)) (X : D) (a : K) :
    Function.Bijective (differential c K hK X a) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have sur (u : D) (b : K) : Function.Surjective (differential c K hK u b) :=
    LinearMap.range_eq_top.mp (cartanRank c K hK (codisjoint_iff.mp hc.2) u b)
  have inj : Function.Injective (differential c K hK 0 1) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,w⟩ h
    have hf := (differentialFormula c K hK 0 1).2 v w
    change differential c K hK 0 1 (v,w) =
      leftExp c (Complex.I • (0 : E)) (Complex.I • (v : E)) + (w : E) at hf
    rw [smul_zero,leftExpZero,h] at hf
    have hw : (w : E) = 0 := by
      have e : (w : E) = -(Complex.I • (v : E)) := eq_neg_of_add_eq_zero_left
        (by rw [add_comm]; exact hf.symm)
      refine Submodule.disjoint_def.mp hc.1 w.val w.property ?_
      rw [e]
      exact (imaginary D).neg_mem ⟨v.val,v.property,rfl⟩
    rw [hw,add_zero] at hf
    have hv := (smul_eq_zero.mp hf.symm).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext hv) (Subtype.ext hw)
  have hr : Module.finrank ℝ (D × D) = Module.finrank ℝ E :=
    (LinearEquiv.ofBijective (differential c K hK 0 1) ⟨inj,sur _ _⟩).finrank_eq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr (sur X a),sur X a⟩

private def shift (X : D) (a : K) (p : D × D) : D × K :=
  (X+p.1,expIn c K hK p.2 * a)

private lemma shift_zero (X : D) (a : K) : shift c K hK X a 0 = (X,a) := by
  refine Prod.ext (add_zero X) (Subtype.ext ?_)
  change c.exp (0 : E) * (a : G) = a
  rw [c.exp_zero,one_mul]

private lemma shift_continuous (X : D) (a : K) : Continuous (shift c K hK X a) := by
  have h : Continuous (expIn c K hK) :=
    ((expContinuous c).comp (compactLie c K hK).subtypeL.continuous).subtype_mk _
  exact (continuous_const.add continuous_fst).prodMk ((h.comp continuous_snd).mul_const a)

variable [ChartedSpace E G]
    (hm : MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) (fun z : G × G => z.1 * z.2))
    (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm y)

include hm hol di in
private lemma step (hc : IsCompl D (imaginary D)) (X : D) (a : K) :
    let m := cartan c K hK ∘ shift c K hK X a
    map m (𝓝 0) = 𝓝 (cartan c K hK (X,a)) ∧ ∃ V ∈ 𝓝 0, InjOn m V := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : CompleteSpace (D × D) := FiniteDimensional.completeSpace ℝ (D × D)
  let pt := cartan c K hK (X,a)
  let q := c.exp (Complex.I • (X : E))
  let T := fun g : G => q⁻¹ * (g * (a : G)⁻¹)
  let m := fun p : D × D => cartan c K hK (X+p.1,expIn c K hK p.2 * a)
  let f := transported c K hK X a
  have defn (p : D × D) : f p = c.exp.symm (T (m p)) := by
    unfold f transported
    rw [expMinus]
  have hp : T pt = 1 := by
    change q⁻¹ * (q * (a : G) * (a : G)⁻¹) = 1
    rw [mul_inv_cancel_right,inv_mul_cancel]
  have ht : (1 : G) ∈ c.exp.target := by
    simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  have hz : c.exp.symm (1 : G) = 0 := by
    simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem
  have hm₀ : m 0 = pt := by
    change c.exp (Complex.I • ((X+(0 : D) : D) : E)) *
      (c.exp (0 : E) * (a : G)) = q * (a : G)
    rw [add_zero,c.exp_zero,one_mul]
  let R := fun z : E × E => q⁻¹ * (c.exp (Complex.I • ((X : E)+z.1)) * c.exp z.2)
  let j : D × D →L[ℝ] E × E := (compactLie c K hK).subtypeL.prodMap (compactLie c K hK).subtypeL
  have hj (p : D × D) : R (j p) = T (m p) := by
    change q⁻¹ * (c.exp (Complex.I • ((X : E)+(p.1 : E))) * c.exp (p.2 : E)) =
      q⁻¹ * (c.exp (Complex.I • ((X : E)+(p.1 : E))) *
        (c.exp (p.2 : E) * (a : G)) * (a : G)⁻¹)
    rw [←mul_assoc (c.exp _) (c.exp _) (a : G),mul_inv_cancel_right]
  have dR : MDifferentiable 𝓘(ℂ,E × E) 𝓘(ℂ,E) R := by
    intro z
    have dp : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun u : E × E => Complex.I • ((X : E) + u.1)) z :=
      mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
    have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun u : E × E => u.2) z :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    have mul {a b : E × E → G}
        (da : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) a z)
        (db : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b z) :
        MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun w => a w * b w) z :=
      (hm _).comp z (da.prodMk db)
    exact mul mdifferentiableAt_const (mul ((hol _).comp z dp) ((hol _).comp z ds))
  have R₀ : R 0 = 1 := by rw [←j.map_zero,hj,hm₀,hp]
  have hR : Tendsto R (𝓝 0) (𝓝 1) := R₀ ▸ dR.continuous.tendsto 0
  have ds : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (c.exp.symm ∘ R) z := by
    filter_upwards [hR.eventually di] with z hz'
    exact mdifferentiableAt_iff_differentiableAt.mp (hz'.comp z (dR z))
  have df : ContDiffAt ℝ ∞ f 0 := by
    have fe : f = (c.exp.symm ∘ R) ∘ j := by
      funext p
      simp only [Function.comp_apply,hj,defn]
    rw [fe]
    have h := contDiffAt_of_eventually_differentiableAt ds
    rw [←j.map_zero] at h
    exact h.comp 0 j.contDiff.contDiffAt
  have hbij : Function.Bijective (fderiv ℝ f 0) := invertible c K hK hc X a
  let e : (D × D) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap hbij).toContinuousLinearEquiv
  have d : HasFDerivAt f (e : (D × D) →L[ℝ] E) 0 :=
    (df.differentiableAt (by simp)).hasFDerivAt
  let b := ContDiffAt.toOpenPartialHomeomorph f df d (by simp)
  have hb : 0 ∈ b.source := df.mem_toOpenPartialHomeomorph_source d (by simp)
  have op := (df.hasStrictFDerivAt d (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr e.surjective)
  have fz : f 0 = 0 := by rw [defn,hm₀,hp,hz]
  rw [fz] at op
  have n : Tendsto (fun y => T (m y)) (𝓝 0) (𝓝 1) := by
    simp_rw [←hj]
    exact hR.comp (by simpa only [j.map_zero] using j.continuous.tendsto 0)
  have near : Tendsto T (𝓝 pt) (𝓝 1) := by
    rw [←hp]
    exact (show Continuous T by unfold T; fun_prop).tendsto _
  have hnear : Tendsto (c.exp.symm ∘ T) (𝓝 pt) (𝓝 0) := by
    rw [←hz]
    exact (c.exp.symm.continuousAt ht).tendsto.comp near
  change Filter.map m (𝓝 0) = 𝓝 pt ∧ ∃ V ∈ 𝓝 (0 : D × D), InjOn m V
  refine ⟨le_antisymm ?_ ?_,b.source,b.open_source.mem_nhds hb,?_⟩
  · have hc₀ : Continuous m := by
      have hCart : Continuous (cartan c K hK) :=
        ((expContinuous c).comp (continuous_const.smul
          ((compactLie c K hK).subtypeL.continuous.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)
      exact hCart.comp (shift_continuous c K hK X a)
    exact (show Tendsto m (𝓝 0) (𝓝 pt) from hm₀ ▸ hc₀.tendsto 0)
  · rw [Filter.le_map_iff]
    intro U hU
    have im : f '' (U ∩ {y | T (m y) ∈ c.exp.target}) ∈ 𝓝 (0 : E) := by
      rw [←op]
      exact image_mem_map (inter_mem hU (n (c.exp.open_target.mem_nhds ht)))
    filter_upwards [hnear im,near (c.exp.open_target.mem_nhds ht)] with z hz1 hz2
    obtain ⟨p,⟨hpu,hp1⟩,hp2⟩ := hz1
    have eq : T (m p) = T z := c.exp.symm.injOn hp1 hz2 ((defn p).symm.trans hp2)
    exact ⟨p,hpu,mul_right_cancel (mul_left_cancel eq)⟩
  · intro v hv w hw h
    apply b.injOn hv hw
    change f v = f w
    rw [defn,defn,h]

include hm hol di in
/-- The exponential chart reads the compact subgroup as a linear subspace.
Indeed an element of the compact subgroup has zero imaginary part. -/
theorem compactLog (hc : IsCompl D (imaginary D)) (hB : imaginaryBound c K) :
    ∀ᶠ v in 𝓝 (0 : E), c.exp v ∈ K ↔ v ∈ D := by
  let m := cartan c K hK ∘ shift c K hK 0 1
  have op : Filter.map m (𝓝 0) = 𝓝 1 := by
    have h := (step c K hK hm hol di hc 0 1).1
    have h1 : cartan c K hK (0,1) = 1 := by
      change c.exp (Complex.I • (0 : E)) * 1 = 1
      rw [smul_zero,c.exp_zero,one_mul]
    rw [h1] at h
    exact h
  have hsub : ∀ᶠ p : D × D in 𝓝 0, (p.2 : E) ∈ c.exp.source := by
    have ht : Tendsto (fun p : D × D => (p.2 : E)) (𝓝 0) (𝓝 0) :=
      ((compactLie c K hK).subtypeL.continuous.comp continuous_snd).tendsto 0
    exact ht.eventually (c.exp.open_source.mem_nhds c.zero_mem)
  have hU : m '' {p | (p.2 : E) ∈ c.exp.source} ∈ 𝓝 (1 : G) := by
    rw [←op]
    exact image_mem_map hsub
  have hn : Tendsto c.exp (𝓝 0) (𝓝 1) := by
    rw [← c.exp_zero]
    exact hol.continuous.tendsto _
  filter_upwards [hn hU,c.exp.open_source.mem_nhds c.zero_mem] with v hv hs
  obtain ⟨⟨X,Y⟩,hy,he⟩ := hv
  constructor
  · intro hk
    change c.exp (Complex.I • (((0 : D) + X : D) : E)) *
      (c.exp (Y : E) * 1) = c.exp v at he
    rw [zero_add,mul_one] at he
    have hY : c.exp (Y : E) ∈ K := (expIn c K hK Y).property
    have hi : c.exp (Complex.I • (X : E)) ∈ K := by
      have hk' := K.mul_mem (show c.exp (Complex.I • (X : E)) * c.exp (Y : E) ∈ K from
        he.symm ▸ hk) (K.inv_mem hY)
      rwa [mul_inv_cancel_right] at hk'
    rw [imaginaryZero c K hB K hK X X.property hi,smul_zero,c.exp_zero,one_mul] at he
    exact c.exp.injOn hy hs he ▸ Y.property
  · intro hv
    exact (expIn c K hK ⟨v,hv⟩).property

omit [ChartedSpace E G] in
private lemma shiftSurj (hlog : ∀ᶠ v in 𝓝 (0 : E), c.exp v ∈ K ↔ v ∈ D)
    (X : D) (a : K) : 𝓝 (X,a) ≤ Filter.map (shift c K hK X a) (𝓝 0) := by
  classical
  let f (p : D × K) := (p.2 : G) * (a : G)⁻¹
  let z := c.exp.symm ∘ f
  let j (u : E) : D := if h : u ∈ D then ⟨u,h⟩ else 0
  have ht : (1 : G) ∈ c.exp.target := by
    simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  have hz : c.exp.symm (1 : G) = 0 := by
    simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem
  have hn : Tendsto f (𝓝 (X,a)) (𝓝 1) := by
    simpa only [f,mul_inv_cancel] using
      (show Continuous f by unfold f; fun_prop).tendsto (X,a)
  have hnear : Tendsto z (𝓝 (X,a)) (𝓝 0) := by
    rw [←hz]
    exact (c.exp.symm.continuousAt ht).tendsto.comp hn
  have he : ∀ᶠ p in 𝓝 (X,a), (j (z p) : E) = z p ∧ c.exp (z p) = f p := by
    filter_upwards [hn.eventually (c.exp.open_target.mem_nhds ht),hnear.eventually hlog]
      with p hp hp'
    have h : c.exp (z p) = f p := c.exp.right_inv hp
    have hs : z p ∈ D := hp'.mp (by rw [h]; exact K.mul_mem p.2.property (K.inv_mem a.property))
    exact ⟨by simp only [j,dite_eq_left hs],h⟩
  have h₂ : Tendsto (j ∘ z) (𝓝 (X,a)) (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    exact hnear.congr' (he.mono fun p hp => hp.1.symm)
  have h₁ : Tendsto (fun p : D × K => p.1 - X) (𝓝 (X,a)) (𝓝 0) := by
    simpa using (show Continuous (fun p : D × K => p.1 - X) by fun_prop).tendsto (X,a)
  rw [Filter.le_map_iff]
  intro U hU
  filter_upwards [he,(h₁.prodMk_nhds h₂) hU] with p hp hm'
  refine ⟨(p.1-X,j (z p)),hm',Prod.ext (by change X+(p.1-X) = p.1; abel) (Subtype.ext ?_)⟩
  change c.exp (j (z p) : E) * (a : G) = p.2
  rw [hp.1,hp.2]
  exact inv_mul_cancel_right _ _

include hm hol di in
/-- The Cartan map is a homeomorphism. The proper local product has one
point over the identity, hence exactly one preimage over every point. -/
theorem compactCartanHomeomorphism [ConnectedSpace G] [LocallyCompactSpace G]
    (hc : IsCompl D (imaginary D)) (hB : imaginaryBound c K) :
    IsHomeomorph (cartan c K hK) := by
  have hlog := compactLog c K hK hm hol di hc hB
  have hp := cartanProper c K hK hB
  have ho : IsOpenMap (cartan c K hK) := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨X,a⟩,hu,rfl⟩
    have lim : Tendsto (shift c K hK X a) (𝓝 0) (𝓝 (X,a)) := by
      simpa only [shift_zero] using (shift_continuous c K hK X a).tendsto 0
    have op := (step c K hK hm hol di hc X a).1
    rw [←op]
    apply mem_map.mpr
    filter_upwards [lim (hU.mem_nhds hu)] with p hp
    exact ⟨_,hp,rfl⟩
  refine oneSheet _ hp ho ?_ (0,1) ?_
  · rintro ⟨X,a⟩
    obtain ⟨U,hU,hU'⟩ := (step c K hK hm hol di hc X a).2
    refine ⟨shift c K hK X a '' U,shiftSurj c K hK hlog X a (image_mem_map hU),?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact congrArg (shift c K hK X a) (hU' hu hv he)
  · rintro ⟨X,a⟩ h
    change c.exp (Complex.I • (X : E)) * (a : G) = c.exp (Complex.I • (0 : E)) * 1 at h
    rw [smul_zero,c.exp_zero,one_mul] at h
    have hi : c.exp (Complex.I • (X : E)) ∈ K := by
      rw [eq_inv_of_mul_eq_one_left h]
      exact K.inv_mem a.property
    have hz := imaginaryZero c K hB K hK X X.property hi
    rw [hz,smul_zero,c.exp_zero,one_mul] at h
    exact Prod.ext (Subtype.ext hz) (Subtype.ext h)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
