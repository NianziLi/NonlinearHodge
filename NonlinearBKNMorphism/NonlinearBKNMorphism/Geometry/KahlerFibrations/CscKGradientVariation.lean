import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKPotentialVariation
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKSmoothRealGradient

noncomputable section
open Filter Set
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/-- The identity is needed only on the closed time interval. Uniqueness
of the derivative within it also applies at both endpoints. -/
private theorem onClosedInterval {a f : ℝ → ℝ} {t u c : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ha : DifferentiableAt ℝ a t)
    (hf : HasDerivAt f u t) (he : ∀ s ∈ Icc (0:ℝ) 1, a s = c + 2 * f s) :
    HasDerivAt a (2*u) t := by
  have h : HasDerivWithinAt a (2*u) (Icc (0:ℝ) 1) t :=
    ((hf.const_mul 2).const_add c).hasDerivWithinAt.congr he (he t ht)
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) t ht
  have hr : deriv a t = 2*u :=
    (ha.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (h.derivWithin hu)
  rw [← hr]
  exact ha.hasDerivAt

/-- In the convention dᶜu = -du ∘ J/2 the contraction of the
real gradient with the Kähler form is twice dᶜu. -/
private theorem contraction_ddc {c : Patch n Y} {x : Coord n}
    {A : Coord n → Bilinear n} {W : Coord n → Coord n} {u : Y → ℝ}
    (hu : ContDiffAt ℝ ∞ (u ∘ c.param) x)
    (hg : ∀ᶠ z in 𝓝 x, ∀ v, A z (W z) (Complex.I • v) = fderiv ℝ (u ∘ c.param) z v)
    (v w : Coord n) :
    exteriorOne (fun z => A z (W z)) x v w = 2 * ddc u c x v w ∧
    -exteriorOne (fun z => A z (-W z)) x v w = 2 * ddc u c x v w := by
  have he : (fun z => A z (W z)) =ᶠ[𝓝 x] (2:ℝ) • dc (u ∘ c.param) := by
    filter_upwards [hg] with z hz
    apply ContinuousLinearMap.ext
    intro a
    have h := hz (Complex.I • a)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at h
    rw [Pi.smul_apply,smul_apply,smul_eq_mul,dc_apply,← h]
    ring
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (u ∘ c.param)) x := hu.fderiv_right (by simp)
  have hc : ContDiffAt ℝ ∞ (dc (u ∘ c.param)) x :=
    (contDiffAt_const (c := -(2:ℝ)⁻¹)).smul (hd.clm_comp (contDiffAt_const (c := J n)))
  have hm := congrArg (fun B : Bilinear n => B v w) (dc_exterior hu)
  change localExterior (dc (u ∘ c.param)) x v w = curv (u ∘ c.param) x v w at hm
  rw [localExterior,altJet_apply,curv_apply] at hm
  have hp : exteriorOne (fun z => A z (W z)) x v w = 2 * ddc u c x v w := by
    rw [exteriorOne,he.fderiv_eq,fderiv_const_smul (hc.differentiableAt (by simp))]
    simp only [smul_apply,smul_eq_mul,← mul_sub,hm]
    rfl
  refine ⟨hp,?_⟩
  rw [← hp]
  simp only [exteriorOne,map_neg,fderiv_fun_neg,neg_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The smooth gradient of the time derivative of the potential.
The last identity uses the negative gradient for the transporting flow. -/
theorem gradient_variation {U : Set E} {D : Set (E × ℝ)} (hd : IsOpen D)
    (hsub : U ×ˢ Icc (0:ℝ) 1 ⊆ D) {η : E → ℝ → Forms n Y}
    (ho : ∀ b t, (b,t) ∈ D → Kahler (η b t))
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) (D ×ˢ c.dom))
    {p : E → ℝ → Y → ℝ}
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom))
    {Ω : Forms n Y}
    (he : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      η b t c x v w = Ω c x v w + 2 * ddc (p b t) c x v w) :
    ∃ W : E → ℝ → Patch n Y → Coord n → Coord n,
      (∀ b t, (b,t) ∈ D → PoissonFieldLaw (W b t)) ∧
      (∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun q : (E × ℝ) × Coord n => W q.1.1 q.1.2 c q.2) (D ×ˢ c.dom)) ∧
      (∀ b t, (b,t) ∈ D → ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
        η b t c x (W b t c x) (Complex.I • v) =
          fderiv ℝ (potentialTime p b t ∘ c.param) x v) ∧
      ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
        HasDerivAt (fun s => η b s c x v w) (2 * ddc (potentialTime p b t) c x v w) t ∧
        HasDerivAt (fun s => η b s c x v w)
          (exteriorOne (fun z => η b t c z (W b t c z)) x v w) t ∧
        HasDerivAt (fun s => η b s c x v w)
          (-exteriorOne (fun z => η b t c z (-W b t c z)) x v w) t := by
  have hu := potentialTime_contDiff hd (p := p) hp
  obtain ⟨W,hl,hw,hg⟩ := smoothRealGradient hd ho hs (u := potentialTime p) hu
  refine ⟨W,hl,hw,hg,?_⟩
  intro b hb t ht c x hx v w
  have hbt : (b,t) ∈ D := hsub ⟨hb,ht⟩
  have hq : D ×ˢ c.dom ∈ 𝓝 ((b,t),x) := (hd.prod c.openDom).mem_nhds ⟨hbt,hx⟩
  have htime : ContDiffAt ℝ ∞ (fun s : ℝ => ((b,s),x)) t :=
    (contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const
  have ha : ContDiffAt ℝ ∞ (fun s => η b s c x) t :=
    ContDiffAt.comp (g := fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) t
      ((hs c).contDiffAt hq) htime
  have hscalar : DifferentiableAt ℝ (fun s => η b s c x v w) t :=
    ((ha.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hv := onClosedInterval ht hscalar (ddc_variation hd (p := p) hp b t hbt c x hx v w)
    (c := Ω c x v w) (fun s hs' => he b hb s hs' c x hx v w)
  have hx' : ContDiffAt ℝ ∞ (fun z : Coord n => ((b,t),z)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hux : ContDiffAt ℝ ∞ (potentialTime p b t ∘ c.param) x :=
    ContDiffAt.comp (g := fun q : (E × ℝ) × Coord n =>
      potentialTime p q.1.1 q.1.2 (c.param q.2)) x ((hu c).contDiffAt hq) hx'
  have hgrad : ∀ᶠ z in 𝓝 x, ∀ a, η b t c z (W b t c z) (Complex.I • a) =
      fderiv ℝ (potentialTime p b t ∘ c.param) z a := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    exact hg b t hbt c z hz
  obtain ⟨hp',hn'⟩ := contraction_ddc (A := η b t c) (W := W b t c) hux hgrad v w
  rw [hp',hn']
  exact ⟨hv,hv,hv⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
