import NonlinearBKNMorphism.Algebra.LieTheory.CompactOrbitSeparation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Projection

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Algebra.LieGroups.CosetDescent

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, §5, proof of Proposition 5.28.
   The local product theorem below supplies the homogeneous-space
   coordinates used by the descent argument. Choose an invariant map of
   maximal differential rank. Every invariant scalar function is constant
   in the remaining local coordinates. Separation then identifies these
   local fibres with pieces of actual cosets. -/

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem coordinateChange {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F) (x : E)
    (T : E ≃L[ℝ] F) (hd : HasFDerivAt f (T : E →L[ℝ] F) x)
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ (⇑e = f) ∧
      ∀ᶠ y in 𝓝 (e x), ContDiffAt ℝ ∞ e.symm y := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  have hstrict : HasStrictFDerivAt f (T : E →L[ℝ] F) x :=
    hs.self_of_nhds.hasStrictFDerivAt hd (by simp)
  let e := hstrict.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hcont : ContinuousAt (fun z => T.symm.toContinuousLinearMap.comp (fderiv ℝ f z) -
      ContinuousLinearMap.id ℝ E) x :=
    (continuousAt_const.clm_comp
      (hs.self_of_nhds.continuousAt_fderiv (by simp))).sub continuousAt_const
  have hid : T.symm.toContinuousLinearMap.comp T.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext fun z => T.symm_apply_apply z
  have hsmall : ‖T.symm.toContinuousLinearMap.comp (fderiv ℝ f x) -
      ContinuousLinearMap.id ℝ E‖ < 1 := by
    rw [hd.fderiv, hid, sub_self, norm_zero]
    exact zero_lt_one
  have hb : ∀ᶠ z in 𝓝 x, Function.Bijective (fderiv ℝ f z) := by
    have hnear : ∀ᶠ z in 𝓝 x, ‖T.symm.toContinuousLinearMap.comp (fderiv ℝ f z) -
        ContinuousLinearMap.id ℝ E‖ < 1 :=
      hcont.norm.tendsto.eventually (isOpen_Iio.mem_nhds hsmall)
    filter_upwards [hnear] with z hz
    let L := T.symm.toContinuousLinearMap.comp (fderiv ℝ f z)
    have hinj : Function.Injective L.toLinearMap := by
      intro a b he
      by_contra hne
      have hpos : 0 < ‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hzero : L (a-b) = 0 := (map_sub L a b).trans (sub_eq_zero.mpr he)
      have hlt := ((L - ContinuousLinearMap.id ℝ E).le_opNorm (a-b)).trans_lt
        (mul_lt_mul_of_pos_right hz hpos)
      change ‖L (a-b) - (a-b)‖ < 1 * ‖a-b‖ at hlt
      rw [hzero, zero_sub, norm_neg, one_mul] at hlt
      exact (lt_irrefl _) hlt
    have hsur : Function.Surjective L.toLinearMap :=
      LinearMap.injective_iff_surjective.mp hinj
    constructor
    · intro a b h
      exact hinj (congrArg T.symm h)
    · intro w
      obtain ⟨v,hv⟩ := hsur (T.symm w)
      exact ⟨v,T.symm.injective hv⟩
  refine ⟨e,hx,rfl,?_⟩
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have ht := (e.symm.continuousAt (e.map_source hx)).tendsto
    rw [e.left_inv hx] at ht
    exact ht
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),ht.eventually hs,
    ht.eventually hb] with y hy hsy hby
  let A := (LinearEquiv.ofBijective (fderiv ℝ f (e.symm y)).toLinearMap hby).toContinuousLinearEquiv
  have ha : HasFDerivAt e (A : E →L[ℝ] F) (e.symm y) :=
    (hsy.differentiableAt (by simp)).hasFDerivAt
  exact e.contDiffAt_symm hy ha hsy

private abbrev Null (A : E →L[ℝ] E) := LinearMap.ker A.toLinearMap

private theorem retraction (S : Submodule ℝ E) :
    ∃ P : E →L[ℝ] S, ∀ v : S, P (v : E) = v := by
  obtain ⟨U,hU⟩ := S.exists_isCompl
  let e := Submodule.prodEquivOfIsCompl S U hU
  let p := (LinearMap.fst ℝ S U).comp e.symm.toLinearMap
  refine ⟨p.toContinuousLinearMap,?_⟩
  intro v
  change (e.symm (v : E)).1 = v
  have he : e (v,0) = (v : E) := by
    change (v : E) + ((0 : U) : E) = (v : E)
    exact add_zero _
  rw [← he, e.symm_apply_apply]

private theorem splitDerivative (A : E →L[ℝ] E) :
    ∃ (W : Submodule ℝ E) (Q : E →L[ℝ] W) (P : E →L[ℝ] Null A)
      (T : E ≃L[ℝ] (W × Null A)),
      T.toContinuousLinearMap = (Q.comp A).prod P ∧
      (∀ z, (T z).1 = 0 → A z = 0) ∧
      ∀ v : Null A, T (v : E) = (0,v) := by
  let V := Null A
  let W := LinearMap.range A.toLinearMap
  obtain ⟨P,hP⟩ := retraction V
  obtain ⟨Q,hQ⟩ := retraction W
  let U : E →L[ℝ] (W × V) := (Q.comp A).prod P
  have hU (z : E) : ((U z).1 : E) = A z :=
    congrArg Subtype.val (hQ ⟨A z,⟨z,rfl⟩⟩)
  have hi : Function.Injective U := by
    intro x y h
    have hh : U (x-y) = 0 := by rw [map_sub,h,sub_self]
    have hv : x-y ∈ V := by
      change A (x-y) = 0
      exact (hU (x-y)).symm.trans (congrArg (fun p : W × V => (p.1 : E)) hh)
    have hp : P (x-y) = 0 := congrArg Prod.snd hh
    have he : (⟨x-y,hv⟩ : V) = 0 := (hP _).symm.trans hp
    exact sub_eq_zero.mp (congrArg Subtype.val he)
  have ho : Function.Surjective U := by
    rintro ⟨⟨w,hw⟩,v⟩
    obtain ⟨z,hz⟩ := hw
    change A z = w at hz
    let t : V := v - P z
    refine ⟨z + (t : E),?_⟩
    apply Prod.ext
    · apply Subtype.ext
      rw [hU,map_add,show A (t : E) = 0 from t.property,add_zero,hz]
    · change P (z + (t : E)) = v
      rw [map_add,hP]
      change P z + (v - P z) = v
      rw [add_comm,sub_add_cancel]
  let T := (LinearEquiv.ofBijective U.toLinearMap ⟨hi,ho⟩).toContinuousLinearEquiv
  refine ⟨W,Q,P,T,rfl,?_,?_⟩
  · intro z hz
    exact (hU z).symm.trans (congrArg (fun w : W => (w : E)) hz)
  · intro v
    change (Q (A (v : E)), P (v : E)) = (0,v)
    rw [show A (v : E) = 0 from v.property,map_zero,hP]

variable {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace E H]

private def Good {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (d : OpenPartialHomeomorph D H) (x : D) : Prop :=
  x ∈ d.source ∧ ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ d x ∧
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ d.symm (d x)

private def Test (K : Subgroup H) (A : E →L[ℝ] E) : Prop :=
  ∃ (F : H → E) (c : OpenPartialHomeomorph E H) (x : E),
    RightInvariant K F ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F ∧
    (∀ᶠ z in 𝓝 x, Good (E := E) c z) ∧ HasFDerivAt (fun z => F (c z)) A x

variable [IsManifold 𝓘(ℝ,E) ∞ H]

private theorem leastTest (K : Subgroup H) :
    ∃ A : E →L[ℝ] E, Test K A ∧ ∀ B : E →L[ℝ] E, Test K B →
      Module.finrank ℝ (Null A) ≤ Module.finrank ℝ (Null B) := by
  classical
  let c := chartAt E (1 : H)
  let x := c 1
  have hx : x ∈ c.target := c.map_source (mem_chart_source E 1)
  have hc : ∀ᶠ z in 𝓝 x, Good (E := E) c.symm z := by
    have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    have hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source :=
      contMDiffOn_chart
    filter_upwards [c.open_target.mem_nhds hx] with z hz
    exact ⟨hz,hs.contMDiffAt (c.open_target.mem_nhds hz),
      hf.contMDiffAt (c.open_source.mem_nhds (c.map_target hz))⟩
  have hz : Test K (0 : E →L[ℝ] E) :=
    ⟨fun _ => 0,c.symm,x,fun _ _ => rfl,contMDiff_const,hc,hasFDerivAt_const _ _⟩
  let P := fun n : ℕ => ∃ A : E →L[ℝ] E, Test K A ∧ Module.finrank ℝ (Null A) = n
  have he : ∃ n, P n := ⟨_,0,hz,rfl⟩
  obtain ⟨A,hA,h⟩ := Nat.find_spec he
  refine ⟨A,hA,?_⟩
  intro B hB
  rw [h]
  exact Nat.find_min' he ⟨B,hB,rfl⟩

private theorem verticalDerivative {K : Subgroup H} {A : E →L[ℝ] E}
    {W : Submodule ℝ E} (T : E ≃L[ℝ] (W × Null A))
    (hker : ∀ z, (T z).1 = 0 → A z = 0)
    (ht : ∀ v : Null A, T (v : E) = (0,v))
    (hmin : ∀ B : E →L[ℝ] E, Test K B →
      Module.finrank ℝ (Null A) ≤ Module.finrank ℝ (Null B))
    (π : H → W) (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ π) (hπi : RightInvariant K π)
    (d : OpenPartialHomeomorph (W × Null A) H) (U : Set (W × Null A))
    (ho : IsOpen U) (hd : ∀ y ∈ U, Good (E := E) d y)
    (hfirst : ∀ y ∈ U, π (d y) = y.1)
    (ψ : H → ℝ) (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ψ) (hψi : RightInvariant K ψ)
    (w : W) (v : Null A) (hv : (w,v) ∈ U) :
    HasFDerivAt (fun t : Null A => ψ (d (w,t))) (0 : Null A →L[ℝ] ℝ) v := by
  let V := Null A
  let y : W × V := (w,v)
  let p := T.symm y
  let u := T.toHomeomorph.toOpenPartialHomeomorph.trans d
  have he : ∀ᶠ z in 𝓝 p, T z ∈ U :=
    (T.continuous.tendsto p).eventually (ho.mem_nhds (by simpa only [p,T.apply_symm_apply] using hv))
  have hT : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W × V) ∞ T := contMDiff_iff_contDiff.mpr T.contDiff
  have hTi : ContMDiff 𝓘(ℝ,W × V) 𝓘(ℝ,E) ∞ T.symm :=
    contMDiff_iff_contDiff.mpr T.symm.contDiff
  have hu : ∀ᶠ z in 𝓝 p, Good (E := E) u z := by
    filter_upwards [he] with z hz
    have hh := hd (T z) hz
    exact ⟨⟨Set.mem_univ _,hh.1⟩,hh.2.1.comp z (hT z),
      (hTi _).comp (d (T z)) hh.2.2⟩
  let g := fun z : W × V => ψ (d z)
  let D := fderiv ℝ g y
  have hD : HasFDerivAt g D y :=
    ((contMDiffAt_iff_contDiffAt.mp ((hψ _).comp y (hd y hv).2.1)).differentiableAt
      (by simp)).hasFDerivAt
  have hD' : HasFDerivAt g D (T p) := by
    rw [show T p = y from T.apply_symm_apply _]
    exact hD
  have hkill (t : V) : D (0,t) = 0 := by
    let R := (ContinuousLinearMap.fst ℝ W V).comp T.toContinuousLinearMap
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight t
    let F := fun a => T.symm (π a,L (ψ a))
    have hi : RightInvariant K F := by
      intro a k
      dsimp only [F]
      rw [hπi a k,hψi a k]
    have hm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F := by
      let U₁ := T.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ W V)
      let U₂ := T.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ W V).comp L)
      have h₁ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ U₁ := contMDiff_iff_contDiff.mpr U₁.contDiff
      have h₂ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ U₂ := contMDiff_iff_contDiff.mpr U₂.contDiff
      have eq : F = fun a => U₁ (π a) + U₂ (ψ a) := by
        funext a
        change T.symm (π a,L (ψ a)) = T.symm (π a,0) + T.symm (0,L (ψ a))
        rw [← map_add]
        exact congrArg T.symm (Prod.ext (add_zero _).symm (zero_add _).symm)
      rw [eq]
      exact (h₁.comp hπ).add (h₂.comp hψ)
    let B := T.symm.toContinuousLinearMap.comp
      (R.prod (L.comp (D.comp T.toContinuousLinearMap)))
    have hb : HasFDerivAt (fun z => F (u z)) B p := by
      have hform : HasFDerivAt (fun z => T.symm ((T z).1,L (g (T z)))) B p :=
        T.symm.toContinuousLinearMap.hasFDerivAt.comp p
          (R.hasFDerivAt.prodMk (L.hasFDerivAt.comp p
            (hD'.comp p T.toContinuousLinearMap.hasFDerivAt)))
      apply hform.congr_of_eventuallyEq
      filter_upwards [he] with z hz
      change T.symm (π (d (T z)),L (g (T z))) = T.symm ((T z).1,L (g (T z)))
      rw [hfirst _ hz]
    have hB : Test K B := ⟨F,u,p,hi,hm,hu,hb⟩
    have eq (z : E) : T (B z) = ((T z).1,D (T z) • t) := T.apply_symm_apply _
    have sub : Null B ≤ Null A := by
      intro z hz
      change B z = 0 at hz
      apply hker z
      have h := eq z
      rw [hz,map_zero] at h
      exact congrArg Prod.fst h.symm
    have hk := Submodule.eq_of_le_of_finrank_le sub (hmin B hB)
    have hmem : (t : E) ∈ Null B := by rw [hk]; exact t.property
    change B (t : E) = 0 at hmem
    have h := eq (t : E)
    rw [hmem,map_zero,ht t] at h
    have hz : D (0,t) • t = 0 := congrArg Prod.snd h.symm
    rcases smul_eq_zero.mp hz with hzero | hzero
    · exact hzero
    · subst t
      exact map_zero D
  have hc : HasFDerivAt (fun _ : V => w) (0 : V →L[ℝ] W) v := hasFDerivAt_const _ _
  have hi : HasFDerivAt (fun t : V => (w,t)) (ContinuousLinearMap.inr ℝ W V) v :=
    hc.prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
  have h := hD.comp v hi
  rw [show D.comp (ContinuousLinearMap.inr ℝ W V) = 0 from
    ContinuousLinearMap.ext hkill] at h
  exact h

/-- An ambient smooth product chart whose vertical slices are coset pieces.
Both the direct and inverse changes of coordinates are smooth. -/
structure CosetBox (K : Subgroup H) (W V : Submodule ℝ E) where
  chart : OpenPartialHomeomorph (W × V) H
  coord : H → W
  smooth_coord : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ coord
  invariant : RightInvariant K coord
  base : Set W
  fibre : Set V
  open_base : IsOpen base
  open_fibre : IsOpen fibre
  w₀ : W
  v₀ : V
  hw₀ : w₀ ∈ base
  hv₀ : v₀ ∈ fibre
  source : base ×ˢ fibre ⊆ chart.source
  smooth : ∀ p ∈ base ×ˢ fibre, ContMDiffAt 𝓘(ℝ,W × V) 𝓘(ℝ,E) ∞ chart p
  smooth_inv : ∀ p ∈ base ×ˢ fibre,
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,W × V) ∞ chart.symm (chart p)
  coord_eq : ∀ p ∈ base ×ˢ fibre, coord (chart p) = p.1
  same : ∀ w ∈ base, ∀ v ∈ fibre,
    (QuotientGroup.mk (chart (w,v)) : H ⧸ K) = QuotientGroup.mk (chart (w,v₀))

/-- A local smooth product decomposition for every compact subgroup of a
finite-dimensional real Lie group. -/
theorem exists_cosetBox [T2Space H] [SecondCountableTopology H]
    [IsTopologicalGroup H] [LieGroup 𝓘(ℝ,E) ∞ H]
    (K : Subgroup H) [CompactSpace K] :
    ∃ W V : Submodule ℝ E, Nonempty (CosetBox K W V) := by
  obtain ⟨A,⟨F,c,x,hFi,hF,hc,hA⟩,hmin⟩ := leastTest (E := E) K
  let V := Null A
  obtain ⟨W,Q,P,T,hT,hker,ht⟩ := splitDerivative A
  let π := fun a => Q (F a)
  have hQ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ Q := contMDiff_iff_contDiff.mpr Q.contDiff
  have hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ π := hQ.comp hF
  have hπi : RightInvariant K π := fun a k => congrArg Q (hFi a k)
  let f := fun z : E => (π (c z),P z)
  have hdf : HasFDerivAt f T.toContinuousLinearMap x := by
    rw [hT]
    exact (Q.hasFDerivAt.comp x hA).prodMk P.hasFDerivAt
  have hsf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z := by
    filter_upwards [hc] with z hz
    have h₁ : ContDiffAt ℝ ∞ (fun t => π (c t)) z :=
      contMDiffAt_iff_contDiffAt.mp ((hπ _).comp z hz.2.1)
    exact h₁.prodMk P.contDiff.contDiffAt
  obtain ⟨e,hx,he,hei⟩ := coordinateChange f x T hdf hsf
  let d := e.symm.trans c
  have hgood : ∀ᶠ y in 𝓝 (e x), Good (E := E) d y := by
    have hlim : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have h := (e.symm.continuousAt (e.map_source hx)).tendsto
      rw [e.left_inv hx] at h
      exact h
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),hei,
      hlim.eventually hc,hlim.eventually hsf] with y hy hi hcy hfy
    have h₁ : ContMDiffAt 𝓘(ℝ,W × V) 𝓘(ℝ,E) ∞ e.symm y :=
      contMDiffAt_iff_contDiffAt.mpr hi
    have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,W × V) ∞ e (c.symm (c (e.symm y))) := by
      rw [c.left_inv hcy.1,he]
      exact contMDiffAt_iff_contDiffAt.mpr hfy
    exact ⟨⟨hy,hcy.1⟩,hcy.2.1.comp y h₁,h₂.comp _ hcy.2.2⟩
  have hmem : {y | Good (E := E) d y} ∈ 𝓝 (e x) := hgood
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp hmem
  have hd (y) (hy : y ∈ U) : Good (E := E) d y := hU hy
  have hfirst (y) (hy : y ∈ U) : π (d y) = y.1 := by
    have hy' : y ∈ e.target := (hd y hy).1.1
    have hh := e.right_inv hy'
    rw [he] at hh
    exact congrArg Prod.fst hh
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp ho _ h₀
  let w₀ := (e x).1
  let v₀ := (e x).2
  let S := Metric.ball w₀ r
  let B := Metric.ball v₀ r
  have hw₀ : w₀ ∈ S := Metric.mem_ball_self hr
  have hv₀ : v₀ ∈ B := Metric.mem_ball_self hr
  have hprod : S ×ˢ B ⊆ U := by
    intro p hp
    apply hrU
    change max (dist p.1 w₀) (dist p.2 v₀) < r
    exact max_lt hp.1 hp.2
  refine ⟨W,V,⟨{
    chart := d
    coord := π
    smooth_coord := hπ
    invariant := hπi
    base := S
    fibre := B
    open_base := Metric.isOpen_ball
    open_fibre := Metric.isOpen_ball
    w₀ := w₀
    v₀ := v₀
    hw₀ := hw₀
    hv₀ := hv₀
    source := fun p hp => (hd p (hprod hp)).1
    smooth := fun p hp => (hd p (hprod hp)).2.1
    smooth_inv := fun p hp => (hd p (hprod hp)).2.2
    coord_eq := fun p hp => hfirst p (hprod hp)
    same := ?_ }⟩⟩
  intro w hw v hv
  by_contra hne
  obtain ⟨ψ,hψ,hψi,hneq⟩ := separateCosets (E := E) K _ _ hne
  let g := fun b : V => ψ (d (w,b))
  have hz : ∀ b ∈ B, HasFDerivWithinAt g (0 : V →L[ℝ] ℝ) B b := by
    intro b hb
    exact (verticalDerivative T hker ht hmin π hπ hπi d U ho hd hfirst ψ hψ hψi
      w b (hprod ⟨hw,hb⟩)).hasFDerivWithinAt
  have hle := (convex_ball v₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := fun _ => (0 : V →L[ℝ] ℝ)) (C := 0)
    hz (fun _ _ => le_of_eq norm_zero) hv₀ hv
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hle
  exact hneq hle

end ComplexFiberBundle.Algebra.LieGroups.CosetDescent

end
