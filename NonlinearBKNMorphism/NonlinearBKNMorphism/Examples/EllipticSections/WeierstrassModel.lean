import NonlinearBKNMorphism.Examples.EllipticSections.ProjectiveClosure
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.Order

/-!
# The Weierstrass cubic and the closure of elliptic monodromy

Equality of two plane coordinates gives equal initial data for the
second-order equation of ℘. The order of an analytic zero proves local
uniqueness, and comparing the poles identifies the original points.
An omitted-value argument gives the reverse inclusion on the cubic.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.Weierstrass
open Subexamples.Conic.Elliptic Complex Filter Topology Set
open scoped PeriodPair
variable {M : PeriodPair}

theorem countable (M : PeriodPair) : (M.lattice : Set ℂ).Countable := by
  let f := fun n : ℤ × ℤ ↦ (n.1:ℂ) * M.ω₁ + (n.2:ℂ) * M.ω₂
  refine (countable_range f).mono ?_
  intro z hz
  obtain ⟨m,n,he⟩ := PeriodPair.mem_lattice.mp hz
  exact ⟨(m,n),he⟩

theorem connected {A : Set ℂ} (h : A.Countable) : IsPreconnected Aᶜ :=
  (h.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected

theorem punctured_regular {z : ℂ} :
    ∀ᶠ t in 𝓝[≠] z, t ∉ M.lattice := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [M.compl_lattice_sdiff_singleton_mem_nhds z] with t ht h
  exact fun he ↦ ht ⟨he,h⟩

theorem derivative_nonzero {z : ℂ} (hz : z ∉ M.lattice) :
    ∀ᶠ t in 𝓝[≠] z, ℘'[M] t ≠ 0 := by
  apply (M.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  have he : EqOn ℘'[M] (fun _ ↦ 0) (M.lattice : Set ℂ)ᶜ :=
    M.analyticOnNhd_derivWeierstrassP.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (connected (countable M)) hz h
  let g := fun t ↦ ℘'[M - (0:ℂ)] t * t^3
  have hg : Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
    have hc : ContinuousAt g 0 :=
      (M.analyticAt_derivWeierstrassPExcept 0).continuousAt.mul (continuousAt_id.pow 3)
    have e : g 0 = 0 := by simp [g]
    have he : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [e] at he
  have ht : Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 (2:ℂ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [punctured_regular (M := M),self_mem_nhdsWithin] with t ht h0
    change t ≠ 0 at h0
    have hl := M.derivWeierstrassPExcept_def 0 t
    simp only [ZeroMemClass.coe_zero,sub_zero,he ht,zero_add] at hl
    simp [g,hl,h0]
  exact (show (0:ℂ) ≠ 2 by norm_num) (tendsto_nhds_unique hg ht)

theorem second_derivative {z : ℂ} (hz : z ∉ M.lattice) :
    deriv ℘'[M] z = 6 * ℘[M] z ^ 2 - M.g₂ / 2 := by
  have ha := M.analyticOnNhd_derivWeierstrassP z hz
  have hb := M.analyticOnNhd_weierstrassP z hz
  have hc : ContinuousAt (fun w ↦ 6 * ℘[M] w ^ 2 - M.g₂ / 2) z := by
    have := hb.continuousAt
    fun_prop
  have hd : deriv ℘'[M] =ᶠ[𝓝[≠] z] fun t ↦ 6 * ℘[M] t ^ 2 - M.g₂ / 2 := by
    filter_upwards [derivative_nonzero hz,punctured_regular (M := M)] with t ht hu
    have h : (fun x ↦ ℘'[M] x ^ 2) =ᶠ[𝓝 t] fun x ↦
        4 * ℘[M] x ^ 3 - M.g₂ * ℘[M] x - M.g₃ := by
      filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hu] with x hx
      exact M.derivWeierstrassP_sq x hx
    have hp := (M.analyticOnNhd_weierstrassP t hu).differentiableAt.hasDerivAt
    rw [M.deriv_weierstrassP] at hp
    have hq := (M.analyticOnNhd_derivWeierstrassP t hu).differentiableAt.hasDerivAt
    have e := ((hq.pow 2).congr_of_eventuallyEq h.symm).unique
      ((((hp.pow 3).const_mul 4).sub (hp.const_mul M.g₂)).sub_const M.g₃)
    apply mul_left_cancel₀ (show 2 * ℘'[M] t ≠ 0 from mul_ne_zero two_ne_zero ht)
    norm_num at e
    linear_combination e
  exact tendsto_nhds_unique
    (ha.deriv.continuousAt.continuousWithinAt (s := {z}ᶜ))
    ((hc.continuousWithinAt (s := {z}ᶜ)).congr' hd.symm)

/-- An analytic solution of u'' = u g with zero initial jet vanishes locally. -/
theorem ode_zero {u g : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) (hg : AnalyticAt ℂ g z)
    (h₀ : u z = 0) (h₁ : deriv u z = 0)
    (h : deriv (deriv u) =ᶠ[𝓝 z] u * g) :
    ∀ᶠ t in 𝓝 z, u t = 0 := by
  rw [← analyticOrderAt_eq_top]
  have h₂ := hu.analyticOrderAt_deriv_add_one
  have h₃ := hu.deriv.analyticOrderAt_deriv_add_one
  simp only [h₀,sub_zero] at h₂
  simp only [h₁,sub_zero,analyticOrderAt_congr h,analyticOrderAt_mul hu hg] at h₃
  have hle : analyticOrderAt u z + 1 ≤ analyticOrderAt u z := by
    calc
      _ ≤ analyticOrderAt u z + analyticOrderAt g z + 1 :=
        add_le_add (le_self_add) le_rfl
      _ ≤ _ := h₃.trans_le (by rw [← h₂]; exact le_self_add)
  by_contra hn
  obtain ⟨n,he⟩ := ENat.ne_top_iff_exists.mp hn
  rw [← he,← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at hle
  exact (Nat.not_succ_le_self n) (Nat.cast_le.mp hle)

set_option maxHeartbeats 600000 in
theorem same_germ {s d : ℂ} (hs : s ∉ M.lattice) (ht : s+d ∉ M.lattice)
    (hp : ℘[M] (s+d) = ℘[M] s) (hd : ℘'[M] (s+d) = ℘'[M] s) :
    (fun z ↦ ℘[M] (z+d)) =ᶠ[𝓝 s] ℘[M] := by
  let u := fun z ↦ ℘[M] (z+d) - ℘[M] z
  let g := fun z ↦ 6 * (℘[M] (z+d) + ℘[M] z)
  have a := M.analyticOnNhd_weierstrassP s hs
  have b : AnalyticAt ℂ (fun z ↦ ℘[M] (z+d)) s :=
    (M.analyticOnNhd_weierstrassP (s+d) ht).comp (f := fun t : ℂ ↦ t+d) (by fun_prop)
  have c : AnalyticAt ℂ g s := analyticAt_const.mul (b.add a)
  have hN : ∀ᶠ z in 𝓝 s, z ∉ M.lattice ∧ z+d ∉ M.lattice :=
    Filter.Eventually.and (M.isClosed_lattice.isOpen_compl.mem_nhds hs)
      (((continuous_id.add (continuous_const (y := d))).continuousAt).preimage_mem_nhds
        (M.isClosed_lattice.isOpen_compl.mem_nhds ht))
  have hu : deriv u =ᶠ[𝓝 s] (fun z ↦ ℘'[M] (z+d) - ℘'[M] z) := by
    filter_upwards [hN] with z hz
    have ha := (M.analyticOnNhd_weierstrassP z hz.1).differentiableAt.hasDerivAt
    have hb := (M.analyticOnNhd_weierstrassP (z+d) hz.2).differentiableAt.hasDerivAt
    rw [M.deriv_weierstrassP] at ha hb
    simpa only [mul_one] using! ((hb.comp z ((hasDerivAt_id' z).add_const d)).sub ha).deriv
  have hu' : deriv (deriv u) =ᶠ[𝓝 s] u * g := by
    refine hu.deriv.trans ?_
    filter_upwards [hN] with z hz
    have ha := (M.analyticOnNhd_derivWeierstrassP z hz.1).differentiableAt.hasDerivAt
    have hb := (M.analyticOnNhd_derivWeierstrassP (z+d) hz.2).differentiableAt.hasDerivAt
    rw [second_derivative hz.1] at ha
    rw [second_derivative hz.2] at hb
    have e := ((hb.comp z ((hasDerivAt_id' z).add_const d)).sub ha).deriv
    change deriv ((℘'[M] ∘ fun x ↦ x+d) - ℘'[M]) z = _
    rw [e]
    simp [u,g]
    ring
  have hr := ode_zero (u := u) (b.sub a) c (sub_eq_zero.mpr hp)
    (hu.eq_of_nhds.trans (sub_eq_zero.mpr hd)) hu'
  exact hr.mono fun _ h ↦ sub_eq_zero.mp h

set_option maxHeartbeats 600000 in
theorem same_point {s d : ℂ} (hs : s ∉ M.lattice) (ht : s+d ∉ M.lattice)
    (hp : ℘[M] (s+d) = ℘[M] s) (hd : ℘'[M] (s+d) = ℘'[M] s) : d ∈ M.lattice := by
  let T := (M.lattice : Set ℂ) ∪ (fun z ↦ z+d) ⁻¹' M.lattice
  have c : T.Countable := (countable M).union ((countable M).preimage (add_left_injective d))
  have ha : AnalyticOnNhd ℂ (fun z ↦ ℘[M] (z+d)) Tᶜ :=
    fun z hz ↦ (M.analyticOnNhd_weierstrassP (z+d) (fun h ↦ hz (Or.inr h))).comp
      (f := fun t : ℂ ↦ t+d) (by fun_prop)
  have hb : AnalyticOnNhd ℂ ℘[M] Tᶜ :=
    fun z hz ↦ M.analyticOnNhd_weierstrassP z (fun h ↦ hz (Or.inl h))
  have he := ha.eqOn_of_preconnected_of_eventuallyEq hb (connected c)
    (show s ∈ Tᶜ from fun h ↦ h.elim hs ht) (same_germ hs ht hp hd)
  by_contra hn
  have h0 : (0:ℂ)+d ∉ M.lattice := by simpa
  have hN : ∀ᶠ z in 𝓝 (0:ℂ), z+d ∉ M.lattice :=
    ((continuous_id.add (continuous_const (y := d))).continuousAt).preimage_mem_nhds
      (M.isClosed_lattice.isOpen_compl.mem_nhds h0)
  let g := fun z ↦ (℘[M] (z+d) - ℘[M - (0:ℂ)] z) * z^2
  have hg : ContinuousAt g 0 :=
    (((M.analyticOnNhd_weierstrassP _ h0).continuousAt.comp (f := fun t : ℂ ↦ t+d)
      (by fun_prop)).sub
      (M.analyticAt_weierstrassPExcept _).continuousAt).mul (continuousAt_id.pow 2)
  have hg' : Tendsto g (𝓝[≠] 0) (𝓝 (0:ℂ)) := by
    have ht' : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
    rwa [show g 0 = 0 by simp [g]] at ht'
  have h1 : Tendsto g (𝓝[≠] 0) (𝓝 (1:ℂ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds, punctured_regular (M := M),
      self_mem_nhdsWithin] with z hz hz' h0'
    change z ≠ 0 at h0'
    have e : ℘[M] (z+d) = ℘[M] z := he (fun h ↦ h.elim hz' hz)
    have h := M.weierstrassPExcept_def 0 z
    simp only [ZeroMemClass.coe_zero,sub_zero] at h
    simp [g,e,h,h0']
  exact zero_ne_one (tendsto_nhds_unique hg' h1)

theorem model_injective (M : PeriodPair) : Function.Injective (model M) := by
  intro x y h
  obtain ⟨s,rfl⟩ := (covering M).surjective x
  obtain ⟨t,rfl⟩ := (covering M).surjective y
  rw [model_projection,model_projection] at h
  obtain ⟨c,he⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have hc : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact nonzero M s he.symm
  have h₂ := congrFun he 2
  by_cases hs : s ∈ M.lattice <;> by_cases ht : t ∈ M.lattice
  · exact ((QuotientAddGroup.eq_zero_iff (N := group M) _).mpr hs).trans
      ((QuotientAddGroup.eq_zero_iff (N := group M) _).mpr ht).symm
  · simp [coordinates,hs,ht,hc] at h₂
  · simp [coordinates,hs,ht] at h₂
  simp [coordinates,hs,ht] at h₂
  subst c
  rw [one_smul] at he
  have hp : ℘[M] t = ℘[M] s := by simpa [coordinates,ht,hs] using congrFun he 0
  have hd : ℘'[M] t = ℘'[M] s := by simpa [coordinates,ht,hs] using congrFun he 1
  have H : t-s ∈ M.lattice :=
    same_point hs (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
  have h' : projection M (t-s) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr H
  rw [map_sub,sub_eq_zero] at h'
  exact h'.symm

set_option maxHeartbeats 600000 in
/-- The omitted-value argument on the plane also reaches each branch point. -/
theorem surjective_P (M : PeriodPair) (r : ℂ) :
    ∃ z : ℂ, z ∉ M.lattice ∧ ℘[M] z = r := by
  classical
  by_contra! h
  let f := fun z ↦ if z ∈ M.lattice then (0:ℂ) else (℘[M] z - r)⁻¹
  have hf (z : ℂ) (l : M.lattice) : f (z + l) = f z := by
    have he : z + l.val ∈ M.lattice ↔ z ∈ M.lattice :=
      M.lattice.toAddSubgroup.add_mem_cancel_right l.property
    unfold f
    rw [he,M.weierstrassP_add_coe]
  have ha : AnalyticAt ℂ f 0 := by
    have hs : AnalyticAt ℂ (fun t ↦
        t^2 / ((℘[M - (0 : ℂ)] t - r) * t^2 + 1)) 0 := by
      have hp := M.analyticAt_weierstrassPExcept 0
      fun_prop (disch := simp)
    apply hs.congr
    filter_upwards [M.compl_lattice_sdiff_singleton_mem_nhds 0] with t ht
    by_cases ht0 : t = 0
    · subst t
      simp [f]
    have ht' : t ∉ M.lattice := fun he ↦ ht ⟨he,ht0⟩
    have e := M.weierstrassPExcept_def 0 t
    simp only [ZeroMemClass.coe_zero,sub_zero] at e
    have he : (℘[M - (0:ℂ)] t - r) * t^2 + 1 = (℘[M] t - r) * t^2 := by
      rw [e]
      norm_num
      field_simp
      ring
    simp [f,ht',he]
    have hne := sub_ne_zero.mpr (h t ht')
    field_simp
  have hd : Differentiable ℂ f := by
    intro z
    by_cases hz : z ∈ M.lattice
    · have hz' : AnalyticAt ℂ f (z-z) := by rwa [sub_self]
      have he : f = fun w ↦ f (w-z) := by
        funext w
        exact (show f w = f (w-z) by simpa using hf (w-z) ⟨z,hz⟩)
      rw [he]
      exact (hz'.comp (f := fun w : ℂ ↦ w-z) (by fun_prop)).differentiableAt
    have hb := ((M.analyticOnNhd_weierstrassP z hz).sub
      (show AnalyticAt ℂ (fun _ : ℂ ↦ r) z from analyticAt_const)).inv (sub_ne_zero.mpr (h z hz))
    apply hb.differentiableAt.congr_of_eventuallyEq
    filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
    exact ite_eq_right ht
  have hb := IsZLattice.isCompact_range_of_periodic M.lattice f hd.continuous
    (fun z l hl ↦ hf z ⟨l,hl⟩)
  obtain ⟨z,hz⟩ := (punctured_regular (M := M) (z := 0)).exists
  have he := hd.apply_eq_apply_of_bounded hb.isBounded z 0
  simp [f,hz,h z hz,sub_eq_zero] at he

open MvPolynomial

def equation (M : PeriodPair) : MvPolynomial (Fin 3) ℂ :=
  X 1 ^ 2 * X 2 - (C 4 * X 0 ^ 3 - C M.g₂ * X 0 * X 2 ^ 2 - C M.g₃ * X 2 ^ 3)

theorem homogeneous (M : PeriodPair) : (equation M).IsHomogeneous 3 := by
  have x := fun i : Fin 3 ↦ isHomogeneous_X ℂ i
  have c := fun r : ℂ ↦ isHomogeneous_C (Fin 3) r
  exact (((x 1).pow 2).mul (x 2)).sub
    ((((c 4).mul ((x 0).pow 3)).sub (((c M.g₂).mul (x 0)).mul ((x 2).pow 2))).sub
      ((c M.g₃).mul ((x 2).pow 3)))

theorem on_cubic (M : PeriodPair) (y : Base M) : Vanishes (equation M) (model M y) := by
  obtain ⟨z,rfl⟩ := (covering M).surjective y
  rw [model_projection,vanishes_iff (homogeneous M)]
  simpa [equation,sub_eq_zero] using cubic M z

theorem affine_point (M : PeriodPair) (x y : ℂ)
    (he : y ^ 2 = 4 * x ^ 3 - M.g₂ * x - M.g₃) :
    ∃ z, coordinates M z = ![x,y,1] := by
  obtain ⟨t,ht,hx⟩ := surjective_P M x
  have hs : ℘'[M] t ^ 2 = y ^ 2 := by rw [M.derivWeierstrassP_sq t ht,hx,he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact ⟨t,by simp [coordinates,ht,hx,h]⟩
  · exact ⟨-t,by simp [coordinates,ht,M.weierstrassP_neg,M.derivWeierstrassP_neg,hx,h]⟩

theorem surjective_cubic (M : PeriodPair) (p : Plane) (hp : Vanishes (equation M) p) :
    ∃ y, model M y = p := by
  let v := p.rep
  have hv : v ≠ 0 := p.rep_ne_zero
  have he : v 1 ^ 2 * v 2 =
      4 * v 0 ^ 3 - M.g₂ * v 0 * v 2 ^ 2 - M.g₃ * v 2 ^ 3 := by
    simpa [equation,sub_eq_zero] using hp v hv p.mk_rep
  suffices ∃ (z c : ℂ), c • coordinates M z = v by
    obtain ⟨z,c,he'⟩ := this
    refine ⟨projection M z,?_⟩
    rw [model_projection,← p.mk_rep,eq_comm]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,he'⟩
  by_cases h : v 2 = 0
  · have h₀ : v 0 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      simpa [h] using he.symm
    refine ⟨0,-v 1 / 2,?_⟩
    funext i
    fin_cases i <;> simp [coordinates,h,h₀]
  have hc : (v 1 / v 2) ^ 2 = 4 * (v 0 / v 2) ^ 3 - M.g₂ * (v 0 / v 2) - M.g₃ := by
    field_simp
    linear_combination he
  obtain ⟨z,hz⟩ := affine_point M _ _ hc
  refine ⟨z,v 2,?_⟩
  rw [hz]
  funext i
  fin_cases i <;> simp <;> field_simp

theorem closure_is_cubic {a : Base M} (ha : ¬ IsOfFinAddOrder a) :
    projectiveClosure (range (model M ∘ Translations.period a)) =
      {p | Vanishes (equation M) p} := by
  rw [closure_model ha]
  ext p
  constructor
  · intro h
    apply h 3 (equation M) (homogeneous M)
    rintro _ ⟨y,rfl⟩
    exact on_cubic M y
  · intro h d P _ hP
    exact hP p (surjective_cubic M p h)

/-- No finite affine point of the cubic is singular. -/
theorem nonsingular_affine (M : PeriodPair) (x y : ℂ)
    (h : y ^ 2 = 4 * x ^ 3 - M.g₂ * x - M.g₃) :
    2 * y ≠ 0 ∨ 12 * x ^ 2 - M.g₂ ≠ 0 := by
  obtain ⟨s,hs,hx⟩ := surjective_P M x
  by_contra! hn
  have h₀ : y = 0 := by simpa using hn.1
  have h₁ : ℘'[M] s = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [M.derivWeierstrassP_sq s hs,hx,← h,h₀]
    norm_num
  let u := fun z ↦ ℘[M] z - x
  let g := fun z ↦ 6 * (℘[M] z + x)
  have ha := M.analyticOnNhd_weierstrassP s hs
  have hu : AnalyticAt ℂ u s := ha.sub analyticAt_const
  have hg : AnalyticAt ℂ g s := analyticAt_const.mul (ha.add analyticAt_const)
  have he : deriv u = ℘'[M] := by
    funext t
    rw [← M.deriv_weierstrassP]
    exact deriv_sub_const x
  have hd : deriv (deriv u) =ᶠ[𝓝 s] u * g := by
    rw [he]
    filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hs] with t ht
    rw [second_derivative ht]
    simp [u,g]
    linear_combination hn.2 / 2
  have hz := ode_zero hu hg (sub_eq_zero.mpr hx) (he.symm ▸ h₁) hd
  have hz' : deriv u =ᶠ[𝓝 s] deriv (fun _ : ℂ ↦ (0:ℂ)) :=
    Filter.EventuallyEq.deriv (show u =ᶠ[𝓝 s] fun _ ↦ 0 from hz)
  rw [he] at hz'
  obtain ⟨t,ht,he'⟩ := ((derivative_nonzero hs).and (hz'.filter_mono nhdsWithin_le_nhds)).exists
  exact ht (by simpa using he')

/-- The three partial derivatives of the homogeneous equation do not
vanish simultaneously, including at the point at infinity. -/
theorem nonsingular (M : PeriodPair) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (he : MvPolynomial.aeval v (equation M) = 0) :
    -12 * v 0 ^ 2 + M.g₂ * v 2 ^ 2 ≠ 0 ∨ 2 * v 1 * v 2 ≠ 0 ∨
      v 1 ^ 2 + 2 * M.g₂ * v 0 * v 2 + 3 * M.g₃ * v 2 ^ 2 ≠ 0 := by
  have hc : v 1 ^ 2 * v 2 =
      4 * v 0 ^ 3 - M.g₂ * v 0 * v 2 ^ 2 - M.g₃ * v 2 ^ 3 := by
    simpa [equation,sub_eq_zero] using he
  by_cases hz : v 2 = 0
  · have hx : v 0 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      simpa [hz] using hc.symm
    have hy : v 1 ≠ 0 := by
      intro h
      apply hv
      funext i
      fin_cases i <;> simp [hz,hx,h]
    exact Or.inr (Or.inr (by simpa [hz] using pow_ne_zero 2 hy))
  have hd : (v 1 / v 2) ^ 2 = 4 * (v 0 / v 2) ^ 3 - M.g₂ * (v 0 / v 2) - M.g₃ := by
    field_simp
    linear_combination hc
  rcases nonsingular_affine M _ _ hd with h|h
  · right
    left
    intro h'
    apply h
    have hy := (mul_eq_zero.mp h').resolve_right hz
    rw [← mul_div_assoc,hy,zero_div]
  · left
    intro h'
    apply h
    field_simp
    linear_combination -h'

abbrev Curve (M : PeriodPair) := {p : Plane // Vanishes (equation M) p}

def uniformization (M : PeriodPair) : Base M ≃ Curve M := by
  let e : Base M → Curve M := fun y ↦ ⟨model M y,on_cubic M y⟩
  refine Equiv.ofBijective e ⟨?_,?_⟩
  · exact fun _ _ h ↦ model_injective M (congrArg Subtype.val h)
  · rintro ⟨p,hp⟩
    obtain ⟨y,hy⟩ := surjective_cubic M p hp
    exact ⟨y,Subtype.ext hy⟩

open scoped Manifold ContDiff

/-- The period image has the full projective cubic as its Zariski closure.
Every matrix representation holomorphic on the uniformizing torus fails
to separate its points. -/
theorem elliptic_obstruction {a : Base M} (ha : ¬ IsOfFinAddOrder a) :
    projectiveClosure (range (model M ∘ Translations.period a)) =
      {p | Vanishes (equation M) p} ∧
    ∀ n (A : Curve M → Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ)
        (fun y ↦ A (uniformization M y) i j)) → ¬ Function.Injective A := by
  refine ⟨closure_is_cubic ha,?_⟩
  intro n A hA hi
  exact (Translations.elliptic_translation ha).2 n (A ∘ uniformization M) hA
    (hi.comp (uniformization M).injective)

end NonlinearBKNMorphism.Examples.EllipticSections.Weierstrass
