import NonlinearBKNMorphism.Geometry.Correspondence.GraphVolume
import NonlinearBKNMorphism.Analysis.Integration.FiberColumns

/-!
# Variation of the local symplectic fiber integral

The partition weight may vary in the base variable. Its derivative
along the horizontal lift remains after applying Stokes in the fiber
variable. This allows different relative charts on the same fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.FiberTransport

open Bochner Graphs.GraphVolume MeasureTheory Filter Set
open scoped Topology ContDiff

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V) {U : Set B} {O : Set V} {b : B}
    {W : B × V → TwoForm (B × V)}

abbrev proj (B V : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := ContinuousLinearMap.fst ℝ B V

def kerBasis (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Module.Basis (Fin d) ℝ (LinearMap.ker (proj B V).toLinearMap) :=
  e.map {
    toFun := fun z => ⟨(0,z),rfl⟩
    invFun := fun x => x.val.2
    left_inv := fun _ => rfl
    right_inv := fun ⟨⟨x,y⟩,h⟩ => by
      change x = 0 at h
      subst x
      rfl
    map_add' := fun _ _ => by exact Subtype.ext (Prod.ext (zero_add _).symm rfl)
    map_smul' := fun _ _ => by exact Subtype.ext (Prod.ext (smul_zero _).symm rfl) }

def density (W : B × V → TwoForm (B × V)) (t : B × V) :=
  Real.sqrt (verticalMatrix (fun j => (0, e j)) (W t)).det

def horizontal (W : B × V → TwoForm (B × V)) (u : B) (t : B × V) :=
  lift (proj B V) (kerBasis e B) (W t) u

structure ClosedChart (U : Set B) (O : Set V) (W : B × V → TwoForm (B × V)) : Prop where
  base : IsOpen U
  fiber : IsOpen O
  regular : ∀ t ∈ U ×ˢ O, ContDiffAt ℝ 1 W t
  mixed : ∀ t ∈ U ×ˢ O, ∀ u v w, extDeriv W t ![u,(0,v),(0,w)] = 0
  positive : ∀ t ∈ U ×ˢ O, 0 < (verticalMatrix (fun j => (0, e j)) (W t)).det

namespace ClosedChart
variable {e} (C : ClosedChart e U O W) {t : B × V}

include C

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] in
theorem regular_density (ht : t ∈ U ×ˢ O) :
    ContDiffAt ℝ 1 (density e W) t :=
  density_regular (proj B V) (kerBasis e B) (C.regular t ht) (C.positive t ht).ne'

theorem regular_horizontal (ht : t ∈ U ×ˢ O) (u : B) :
    ContDiffAt ℝ 1 (horizontal e W u) t :=
  (lift_regular (proj B V) (kerBasis e B)
    (invertible _ _ _ (fun x => ⟨(x,0),rfl⟩) (C.positive t ht).ne')
      (C.regular t ht)).clm_apply contDiffAt_const

theorem horizontal_iff (ht : t ∈ U ×ˢ O) (u : B) (v : B × V) :
    horizontal e W u t = v ↔ v.1 = u ∧ ∀ j, W t ![v,(0,e j)] = 0 :=
  lift_iff (proj B V) (kerBasis e B) (W t)
    (invertible _ _ _ (fun x => ⟨(x,0),rfl⟩) (C.positive t ht).ne') u v

theorem horizontal_spec (ht : t ∈ U ×ˢ O) (u : B) :
    (horizontal e W u t).1 = u ∧ ∀ j, W t ![horizontal e W u t,(0,e j)] = 0 :=
  (C.horizontal_iff ht u _).mp rfl

def component (j : Fin d) : B × V →L[ℝ] ℝ :=
  ((e.coord j).toContinuousLinearMap).comp (ContinuousLinearMap.snd ℝ B V)

omit C [FiniteDimensional ℝ B] in
private theorem expansion (v : B × V) :
    (∑ j, component (e := e) j v • ((0,e j) : B × V)) = (0,v.2) := by
  ext
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_sum,Prod.smul_snd]
    exact e.sum_repr _

theorem liouville (ht : t ∈ U ×ˢ O) (u : B) :
    fderiv ℝ (density e W) t (horizontal e W u t) + density e W t *
      (∑ j, component (e := e) j (fderiv ℝ (horizontal e W u) t (0,e j))) = 0 := by
  let L := horizontal e W u
  let M := Matrix.of fun i j => component (e := e) i (fderiv ℝ L t (0,e j))
  have hL := (C.regular_horizontal ht u).differentiableAt one_ne_zero
  have hh := (C.base.prod C.fiber).eventually_mem ht
  have hg : proj B V ∘ L =ᶠ[𝓝 t] fun _ => u := hh.mono fun _ h => (C.horizontal_spec h u).1
  have df := hg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp t (proj B V).differentiableAt hL, (proj B V).fderiv, fderiv_fun_const] at df
  refine liouville_density_of_closed (ρ := density e W) (L := L) (W := W) (fun j => (0,e j)) M
    ((C.regular_density ht).differentiableAt one_ne_zero)
    ((C.regular t ht).differentiableAt one_ne_zero) hL
    (Real.sqrt_pos_of_pos (C.positive t ht)).ne'
    (hh.mono fun y hy => Real.sq_sqrt (C.positive y hy).le)
    (fun _ _ => C.mixed t ht _ _ _)
    (hh.mono fun _ h => (C.horizontal_spec h u).2) ?_
  intro j
  have h : (fderiv ℝ L t (0,e j)).1 = 0 := DFunLike.congr_fun df (0,e j)
  exact Eq.trans (b := (0,(fderiv ℝ L t (0,e j)).2)) (Prod.ext h rfl)
    (expansion (e := e) _).symm

def flux (e : Module.Basis (Fin d) ℝ V) (W : B × V → TwoForm (B × V))
    (χ : B × V → ℝ) (u b : B) (j : Fin d) (z : V) : ℝ :=
  (χ * density e W) (b,z) * component (e := e) j (horizontal e W u (b,z))

theorem divergence {χ : B × V → ℝ} {z : V} (ht : (b,z) ∈ U ×ˢ O)
    (hχ : ContDiffAt ℝ 1 χ (b,z)) (u : B) :
    (∑ j, fderiv ℝ (flux e W χ u b j) z (e j)) =
      fderiv ℝ χ (b,z) (horizontal e W u (b,z)) * density e W (b,z) -
        fderiv ℝ (χ * density e W) (b,z) (u,0) := by
  let L := horizontal e W u
  let h := χ * density e W
  let x := (b,z)
  have dr := (C.regular_density ht).differentiableAt one_ne_zero
  have dχ := hχ.differentiableAt one_ne_zero
  have dh := dχ.mul dr
  have dl := (C.regular_horizontal ht u).differentiableAt one_ne_zero
  have term (j : Fin d) : fderiv ℝ (flux e W χ u b j) z (e j) =
      h x * component (e := e) j (fderiv ℝ L x (0,e j)) +
      component (e := e) j (L x) * fderiv ℝ h x (0,e j) := by
    let c : B × V →L[ℝ] ℝ := component (e := e) j
    have hv := (hasFDerivAt_const b z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have dc := (c.hasFDerivAt.comp x dl.hasFDerivAt).comp z hv
    have df := (dh.hasFDerivAt.comp z hv).mul dc
    rw [show fderiv ℝ (flux e W χ u b j) z = _ from df.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply]
    rfl
  have cross := congrArg (fderiv ℝ h x) (expansion (e := e) (L x))
  simp only [map_sum, map_smul, smul_eq_mul] at cross
  have hl : (u,(0 : V)) + (0,(L x).2) = L x := by
    ext
    · exact (add_zero u).trans (C.horizontal_spec ht u).1.symm
    · simp
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum, cross]
  change h x * (∑ j, component (e := e) j (fderiv ℝ L x (0,e j))) +
    fderiv ℝ h x (0,(L x).2) = fderiv ℝ χ x (L x) * density e W x - fderiv ℝ h x (u,0)
  have split' := congrArg (fderiv ℝ h x) hl
  rw [map_add] at split'
  rw [eq_sub_iff_add_eq, add_assoc, add_comm (fderiv ℝ h x _), split',
    show fderiv ℝ h x = _ from fderiv_mul dχ dr, add_apply]
  simp only [smul_apply, smul_eq_mul,h,Pi.mul_apply]
  have q : fderiv ℝ (density e W) x (L x) + density e W x *
      (∑ j, component (e := e) j (fderiv ℝ L x (0,e j))) = 0 := C.liouville ht u
  linear_combination χ x * q

variable {χ : B × V → ℝ} {K : Set V} (hK : IsCompact K) (hin : K ⊆ O)
    (hχ : ∀ t ∈ U ×ˢ O, ContDiffAt ℝ 1 χ t)
    (hs : ∀ x ∈ U, ∀ z ∉ K, χ (x,z) = 0)

def variation (e : Module.Basis (Fin d) ℝ V) (W : B × V → TwoForm (B × V))
    (χ : B × V → ℝ) (u b : B) (z : V) : ℝ :=
  fderiv ℝ χ (b,z) (horizontal e W u (b,z)) * density e W (b,z)

include hK hin hχ hs

omit hin hχ [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem cutoff_zero (hb : b ∈ U) (z : V) (hz : z ∉ K) :
    χ =ᶠ[𝓝 (b,z)] fun _ => (0 : ℝ) :=
  ((C.base.prod hK.isClosed.isOpen_compl).eventually_mem
    (show (b,z) ∈ U ×ˢ Kᶜ from ⟨hb,hz⟩)).mono fun _ hp => hs _ hp.1 _ hp.2

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] in
theorem integrand_regular (hb : b ∈ U) :
    Continuous (fun z => (χ * density e W) (b,z)) ∧
      tsupport (fun z => (χ * density e W) (b,z)) ⊆ K := by
  have hs' : tsupport (fun z => (χ * density e W) (b,z)) ⊆ K :=
    closure_minimal (fun z hz => by
      by_contra hn
      exact hz (by simp [hs b hb z hn])) hK.isClosed
  refine ⟨continuous_of_tsupport ?_,hs'⟩
  intro z hz
  have ht : (b,z) ∈ U ×ˢ O := ⟨hb,hin (hs' hz)⟩
  exact ((hχ _ ht).mul (C.regular_density ht)).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

private theorem flux_regular (hb : b ∈ U) (u : B) (j : Fin d) :
    ContDiff ℝ 1 (flux e W χ u b j) ∧ tsupport (flux e W χ u b j) ⊆ K := by
  have hs' : tsupport (flux e W χ u b j) ⊆ K :=
    closure_minimal (fun z hz => by
      by_contra hn
      exact hz (by simp [flux,hs b hb z hn])) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hs'⟩
  intro z
  by_cases hz : z ∈ K
  · have ht : (b,z) ∈ U ×ˢ O := ⟨hb,hin hz⟩
    exact (((hχ _ ht).mul (C.regular_density ht)).mul
      ((component (B := B) (e := e) j).contDiff.contDiffAt.comp (b,z)
      (C.regular_horizontal ht u))).comp z (contDiffAt_const.prodMk contDiffAt_id)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun hz' => hz (hs' hz')))

theorem variation_regular (hb : b ∈ U) (u : B) :
    Continuous (variation e W χ u b) ∧ tsupport (variation e W χ u b) ⊆ K := by
  have hs' : tsupport (variation e W χ u b) ⊆ K :=
    closure_minimal (fun z hz => by
      by_contra hn
      have h := C.cutoff_zero hK hs hb z hn
      exact hz (by simp [variation,h.fderiv_eq])) hK.isClosed
  refine ⟨continuous_of_tsupport ?_,hs'⟩
  intro z hz
  have ht : (b,z) ∈ U ×ˢ O := ⟨hb,hin (hs' hz)⟩
  exact ((((hχ _ ht).continuousAt_fderiv one_ne_zero).clm_apply
    (C.regular_horizontal ht u).continuousAt).mul (C.regular_density ht).continuousAt).comp
    (continuousAt_const.prodMk continuousAt_id)

variable [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [ν.IsAddHaarMeasure]

def mass (e : Module.Basis (Fin d) ℝ V) (W : B × V → TwoForm (B × V))
    (χ : B × V → ℝ) (ν : Measure V) (b : B) : ℝ :=
  ∫ z, (χ * density e W) (b,z) ∂ν

/-- The chart integral is differentiable and the derivative is the
integral of the horizontal derivative of the moving cutoff. -/
theorem transport (hb : b ∈ U) :
    DifferentiableAt ℝ (mass e W χ ν) b ∧ ∀ u : B,
      fderiv ℝ (mass e W χ ν) b u = ∫ z, variation e W χ u b z ∂ν := by
  let f (a : B) (z : V) := (χ * density e W) (a,z)
  let P (z : V) := fderiv ℝ (fun a => f a z) b
  have hc : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ K) := by
    intro t ht
    have h : t ∈ U ×ˢ O := ⟨ht.1,hin ht.2⟩
    exact ((hχ t h).mul (C.regular_density h)).contDiffWithinAt
  have h : HasFDerivAt (mass e W χ ν) (∫ z in K, P z ∂ν) b := by
    have hd : HasFDerivAt (fun a => ∫ z in K, f a z ∂ν) (∫ z in K, P z ∂ν) b :=
      hasFDerivAt_integral_of_contDiffOn (C.base.mem_nhds hb) hK
        hK.measure_lt_top.ne (Set.Subset.refl _) hc
    apply hd.congr_of_eventuallyEq
    filter_upwards [C.base.eventually_mem hb] with a ha
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by simp [hs a ha z hz])).symm
  refine ⟨h.differentiableAt,fun u => ?_⟩
  have hp : ContinuousOn P K := (hc.fderiv_left C.base (n := 0)).continuousOn.comp
    (f := fun z : V => (b,z)) (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz => ⟨hb,hz⟩)
  have hv := C.variation_regular hK hin hχ hs hb u
  have hk : (∫ z in K, variation e W χ u b z ∂ν) = ∫ z, variation e W χ u b z ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by by_contra hn; exact hz (hv.2 (subset_tsupport _ hn)))
  rw [h.fderiv,ContinuousLinearMap.integral_apply (hp.integrableOn_compact hK),← hk]
  let D (j : Fin d) (z : V) := fderiv ℝ (flux e W χ u b j) z (e j)
  have hd (j) := C.flux_regular hK hin hχ hs hb u j
  have hdi (j) : IntegrableOn (D j) K ν :=
    (((hd j).1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact hK
  have hv0 (j) : (∫ z in K, D j z ∂ν) = 0 := by
    have hs' : tsupport (D j) ⊆ K :=
      (tsupport_fderiv_apply_subset ℝ _).trans (hd j).2
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by by_contra hn; exact hz (hs' (subset_tsupport _ hn)))]
    exact chart_stokes ν _ _ (hd j).1 (hK.of_isClosed_subset (isClosed_tsupport _) (hd j).2)
  apply sub_eq_zero.mp
  rw [← integral_sub ((hp.clm_apply continuousOn_const).integrableOn_compact hK)
    (hv.1.continuousOn.integrableOn_compact hK)]
  have eq : (∫ z in K, P z u - variation e W χ u b z ∂ν) =
      ∫ z in K, -(∑ j, D j z) ∂ν := by
    refine setIntegral_congr_fun hK.measurableSet (fun z hz => ?_)
    have ht : (b,z) ∈ U ×ˢ O := ⟨hb,hin hz⟩
    have df := (((hχ _ ht).mul (C.regular_density ht)).differentiableAt
      one_ne_zero).hasFDerivAt.comp b ((hasFDerivAt_id (𝕜 := ℝ) b).prodMk
        (hasFDerivAt_const z b))
    have hh : P z u = fderiv ℝ (χ * density e W) (b,z) (u,0) := by
      rw [show P z = _ from df.fderiv]
      simp
      rfl
    unfold D
    rw [C.divergence ht (hχ _ ht) u, neg_sub, hh]
    rfl
  rw [eq, integral_neg, integral_finsetSum _ (fun j _ => hdi j)]
  simp [hv0]

end ClosedChart
end NonlinearBKNMorphism.Coupling.FiberTransport

