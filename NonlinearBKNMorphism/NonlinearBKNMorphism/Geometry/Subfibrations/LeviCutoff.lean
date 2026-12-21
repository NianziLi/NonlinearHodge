import NonlinearBKNMorphism.Geometry.Subfibrations.LeviEstimate
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviUniform
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# A globally defined potential supported over a coordinate neighborhood

For §5, lemma `lem:Sigma_kahler_k0`. The chart in the total space may
depend on the component. The bound uses only the base chart, its cutoff
and the base metric, so the same constant works for every component.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

open Filter Complex Set
open scoped Manifold ContDiff Topology

variable {B D E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]


omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem quartic_smooth (r : B → ℝ) (x : B) (z : E)
    (hr : ContDiffAt ℝ ∞ r x) :
    ContDiffAt ℝ ∞ (fun p : B × E => r p.1 ^ 4 * ‖p.2‖ ^ 2) (x,z) :=
  ((hr.comp (x,z) contDiffAt_fst).pow 4).mul (contDiffAt_snd.norm_sq ℂ)

/-- A bound independent of the fiber coordinate in the closed unit ball. -/
theorem levi_quartic_lower (r : B → ℝ) (x : B) (z : E) (a : B) (b : E)
    (hr : ContDiffAt ℝ ∞ r x) (hz : ‖z‖ ≤ 1) :
    2 * r x ^ 4 * ‖b‖ ^ 2 - 2 * r x ^ 2 * (leviCoeff r x * ‖a‖ ^ 2) ≤
      levi (fun p : B × E => r p.1 ^ 4 * ‖p.2‖ ^ 2) (x,z) ![(a,b),I • (a,b)] := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have h := normSqCutoff_hessian_lower r x z a b hr
  have h' := normSqCutoff_hessian_lower r x z (I • a) (I • b) hr
  rw [norm_smul, norm_smul, norm_I, one_mul, one_mul] at h'
  rw [levi_diag (quartic_smooth r x z hr)]
  have hz' := pow_le_pow_left₀ (norm_nonneg z) hz 2
  rw [one_pow] at hz'
  have he := mul_le_mul_of_nonneg_left hz'
    (show 0 ≤ leviCoeff r x * r x ^ 2 * ‖a‖ ^ 2 by unfold leviCoeff; positivity)
  unfold leviCoeff at *
  refine le_trans ?_ (add_le_add h h')
  linarith only [he]

variable {T S : Type*} [TopologicalSpace T] [ChartedSpace D T]
    [TopologicalSpace S] [ChartedSpace B S]

omit [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem pair_deriv {g : T → B} {h : T → E} {x : T}
    (hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ g x) (hh : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ h x)
    (v : D) :
    (show B × E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B × E) (fun y => (g y,h y)) x v) =
      (show B from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) g x v,
       show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x v) := by
  have hp := (hg.prodMk_space hh).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp x (f := fun y => (g y,h y))
    ((contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst (n := ∞))).mdifferentiableAt (by simp)) hp
  have h₂ := mfderiv_comp x (f := fun y => (g y,h y))
    ((contMDiffAt_iff_contDiffAt.mpr (contDiffAt_snd (n := ∞))).mdifferentiableAt (by simp)) hp
  rw [mfderiv_eq_fderiv, fderiv_fst] at h₁
  rw [mfderiv_eq_fderiv, fderiv_snd] at h₂
  exact Prod.ext (DFunLike.congr_fun h₁.symm v) (DFunLike.congr_fun h₂.symm v)

variable [IsManifold 𝓘(ℂ,D) ∞ T]

/-- Local expression for the Levi form of a composite potential. -/
theorem ddc_local_diag {f : T → ℝ} {g : T → B} {k : B → ℝ} {x : T}
    (he : f =ᶠ[𝓝 x] k ∘ g) (hk : ContDiffAt ℝ ∞ k (g x))
    (hg : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,B) ∞ g x)
    (hr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ g x) (v : D) :
    ddc D f x ![v,(complexJ D T).J x v] =
      let w := (show B from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) g x v)
      levi k (g x) ![w,I • w] := by
  let A := (show D →L[ℝ] B from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) g x)
  change (show D [⋀^Fin 2]→L[ℝ] ℝ from ddc D f x) ![v,I • v] = _
  rw [ddc_local he hk hg hr, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change (levi k (g x)) (A ∘ ![v,I • v]) = levi k (g x) ![A v,I • A v]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact complexJ_mfderiv (hg.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp)) v

variable [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℂ,B) ∞ S]

theorem ddc_cutoff_local {π : T → S} {r : S → ℝ} {h : T → E} {x : T}
    (hπ : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,B) ∞ π x)
    (hπr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ π x)
    (hr : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ r)
    (s : S) (hs : π x ∈ (chartAt B s).source)
    (hh : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ h x)
    (hhr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ h x)
    (hb : ‖h x‖ ≤ 1) (v : D) :
    let a := (show B from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B s) (π x)
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) π x v))
    let b := (show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x v)
    2 * r (π x) ^ 4 * ‖b‖ ^ 2 -
      2 * r (π x) ^ 2 * (leviCoeff (r ∘ (chartAt B s).symm) (chartAt B s (π x)) * ‖a‖ ^ 2) ≤
      ddc D (fun y => r (π y) ^ 4 * ‖h y‖ ^ 2) x ![v,(complexJ D T).J x v] := by
  let c := chartAt B s
  let q := r ∘ c.symm
  let f := fun y => r (π y) ^ 4 * ‖h y‖ ^ 2
  let k := fun p : B × E => q p.1 ^ 4 * ‖p.2‖ ^ 2
  let g := c ∘ π
  have hc : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) ∞ c (π x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hs)
  have hcr : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c (π x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hs)
  have hq : ContDiffAt ℝ ∞ q (g x) := contMDiffAt_iff_contDiffAt.mp
    ((hr _).comp _ (contMDiffOn_chart_symm.contMDiffAt
      (c.open_target.mem_nhds (c.map_source hs))))
  have hk : ContDiffAt ℝ ∞ k (g x,h x) := quartic_smooth q (g x) (h x) hq
  have he : f =ᶠ[𝓝 x] k ∘ (fun y => (g y,h y)) := by
    filter_upwards [hπ.continuousAt.eventually (c.open_source.eventually_mem hs)] with y hy
    change r (π y) ^ 4 * ‖h y‖ ^ 2 = r (c.symm (c (π y))) ^ 4 * ‖h y‖ ^ 2
    rw [c.left_inv hy]
  have hgr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ g x := hcr.comp x hπr
  have hd := ddc_local_diag he hk ((hc.comp x hπ).prodMk_space hh) (hgr.prodMk_space hhr) v
  have hcomp : (show B from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) g x v) =
      (show B from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c (π x) (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) π x v)) :=
    DFunLike.congr_fun (mfderiv_comp x (hcr.mdifferentiableAt (by simp))
      (hπr.mdifferentiableAt (by simp))) v
  let a := (show B from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c (π x) (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) π x v))
  let b := (show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x v)
  have hp : (show B × E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B × E) (fun y => (g y,h y)) x v) =
      (a,b) := (pair_deriv hgr hhr v).trans (Prod.ext hcomp rfl)
  have e := hd.trans (congrArg (fun w : B × E => levi k (g x,h x) ![w,I • w]) hp)
  have hbound := levi_quartic_lower q (g x) (h x) a b hq hb
  rw [show q (g x) = r (π x) from congrArg r (c.left_inv hs)] at hbound
  exact hbound.trans_eq e.symm

variable [IsManifold 𝓘(ℝ,D) ∞ T]

/-- A single global cutoff term for the ramified case. Its smoothness at
the boundary is a consequence of the support condition. The uniform
horizontal error retains the square of the cutoff. -/
theorem ddc_cutoff [FiniteDimensional ℝ B]
    {π : T → S} {r : S → ℝ} {U : Set S} {h : T → E} {Ω : TwoForm B S}
    (hπ : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,B) ∞ π)
    (hπr : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ π)
    (hr : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ r)
    (hU : IsOpen U) (hk : HasCompactSupport r) (hu : tsupport r ⊆ U)
    (s : S) (hs : U ⊆ (chartAt B s).source)
    (hh : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ h (π ⁻¹' U))
    (hhr : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ h (π ⁻¹' U))
    (hb : ∀ x ∈ π ⁻¹' U, ‖h x‖ ≤ 1)
    (hΩ : Hermitian (complexJ B S) Ω) (hc : Continuous (diagonal (complexJ B S) Ω)) :
    let f := fun y => r (π y) ^ 4 * ‖h y‖ ^ 2
    let η := ddc D f
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ f ∧ SmoothTwo η ∧ ClosedTwo η ∧
      TypeEleven (complexJ D T) η ∧ (∀ x, π x ∉ tsupport r → η x = 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, π x ∈ tsupport r → ∀ v : D,
        2 * r (π x) ^ 4 * ‖(show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) h x v)‖ ^ 2 -
          C * r (π x) ^ 2 * pullTwo D π Ω x ![v,(complexJ D T).J x v] ≤
          η x ![v,(complexJ D T).J x v] := by
  let f := fun y => r (π y) ^ 4 * ‖h y‖ ^ 2
  have hzero (x : T) (hx : π x ∉ tsupport r) : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(hπr x).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
    change r (π y) = 0 at hy
    simp [f,hy]
  have ho : IsOpen (π ⁻¹' U) := hU.preimage hπr.continuous
  have hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ f := by
    intro x
    by_cases hx : π x ∈ tsupport r
    · have hn := quartic_smooth (id : ℝ → ℝ) (r (π x)) (h x) contDiffAt_id
      have hpair := ((hr.comp hπr) x).prodMk_space (hhr.contMDiffAt (ho.mem_nhds (hu hx)))
      have hh' := (contMDiffAt_iff_contDiffAt.mpr hn).comp_of_eq hpair rfl
      exact hh'
    · exact contMDiffAt_const.congr_of_eventuallyEq (hzero x hx)
  obtain ⟨h₁,h₂,h₃⟩ := ddc_regular hf
  obtain ⟨C,hC,hbound⟩ := leviCoeff_chart_bound hr hΩ hc s hk (hu.trans hs)
  refine ⟨hf,h₁,h₂,h₃,fun x hx => ddc_zero (hzero x hx),2 * C,by positivity,?_⟩
  intro x hx v
  have hm : π ⁻¹' U ∈ 𝓝 x := ho.mem_nhds (hu hx)
  have hlocal := ddc_cutoff_local (hπ x) (hπr x) hr s (hs (hu hx))
    (hh.contMDiffAt hm) (hhr.contMDiffAt hm) (hb x (hu hx)) v
  have hg := hbound (π x) hx (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) π x v)
  refine le_trans (sub_le_sub_left ?_ _) hlocal
  have he := pullTwo_apply (A := D) Ω π x v ((complexJ D T).J x v)
  rw [complexJ_mfderiv ((hπ x).mdifferentiableAt (by simp))
    ((hπr x).mdifferentiableAt (by simp)) v] at he
  refine (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * r (π x) ^ 2 by positivity)).trans_eq ?_
  exact (show ∀ a : ℝ, 2 * r (π x) ^ 2 * (C * a) = 2 * C * r (π x) ^ 2 * a
    from fun a => by ring) _ |>.trans (congrArg (fun t => 2 * C * r (π x) ^ 2 * t) he.symm)

end NonlinearBKNMorphism.Subfibrations
