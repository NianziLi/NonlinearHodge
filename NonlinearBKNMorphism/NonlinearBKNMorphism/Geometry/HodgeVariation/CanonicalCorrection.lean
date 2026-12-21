import NonlinearBKNMorphism.Geometry.HodgeVariation.CanonicalExtension

noncomputable section
open Filter Topology Set Metric Complex
open scoped ContDiff ContinuousMap
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem analytic_difference {F G a : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z)
    (he : a =ᶠ[𝓝 z] fun w => F w - star (G w)) :
    ContDiffAt ℝ ∞ a z ∧ dbar (dz a) z 1 = 0 := by
  have hG' : ContDiffAt ℝ ∞ (star ∘ G) z :=
    conjCLE.contDiff.contDiffAt.comp z (hG.contDiffAt.restrict_scalars ℝ)
  refine ⟨((hF.contDiffAt.restrict_scalars ℝ).sub hG').congr_of_eventuallyEq he,?_⟩
  have hv : dz a =ᶠ[𝓝 z] deriv F := by
    filter_upwards [eventually_eventually_nhds.mpr he,hF.eventually_analyticAt,
      hG.eventually_analyticAt] with t ht hf hg
    have hs : DifferentiableAt ℝ (star ∘ G) t :=
      conjCLE.differentiableAt.comp t (hg.differentiableAt.restrictScalars ℝ)
    rw [dz_congr ht]
    change dz (fun w => F w - (star ∘ G) w) t = _
    rw [dz_sub (hf.differentiableAt.restrictScalars ℝ) hs,dz_hol hf.differentiableAt,
      dz_star,dbar_eq_zero_of_differentiableAt hg.differentiableAt]
    simp
  rw [dbar_congr_germ hv,dbar_eq_zero_of_differentiableAt hF.deriv.differentiableAt]
  rfl

theorem complex_germ {a : X → ℂ} {x : X}
    (hr : HarmonicGerm x (fun y => (a y).re))
    (hi : HarmonicGerm x (fun y => (a y).im)) :
    ContDiffAt ℝ ∞ (a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ∧
      dbar (dz (a ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) 1 = 0 := by
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  obtain ⟨F,hF,hf⟩ := hr
  obtain ⟨G,hG,hg⟩ := hi
  have ha : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  apply analytic_difference (F := fun w => (F w + I * G w) * (2:ℂ)⁻¹)
    (G := fun w => (I * G w - F w) * (2:ℂ)⁻¹)
  · exact (hF.add (analyticAt_const.mul hG)).mul analyticAt_const
  · exact ((analyticAt_const.mul hG).sub hF).mul analyticAt_const
  filter_upwards [ha.eventually hf,ha.eventually hg,e.open_target.mem_nhds (e.map_source hx)]
    with w h₁ h₂ hw
  change (a (e.symm w)).re = (F (e (e.symm w))).re at h₁
  change (a (e.symm w)).im = (G (e (e.symm w))).re at h₂
  rw [e.right_inv hw] at h₁ h₂
  change a (e.symm w) = _
  apply Complex.ext <;> simp [h₁,h₂,Complex.inv_re,Complex.inv_im] <;> ring

theorem solve_germs (h : ComplexAtlas X) (u : X → ℂ) (α : ↥(forms X 1 1))
    (hp : ∀ x, ∃ f : ↥(forms X 0 0), (dd h f).val x = α.val x ∧
      HarmonicGerm x (fun y => (f.val y - u y).re) ∧
      HarmonicGerm x (fun y => (f.val y - u y).im)) :
    α ∈ LinearMap.range (dd h) := by
  have hu : u ∈ forms X 0 0 := by
    apply smooth00_mem h
    intro x
    obtain ⟨f,_,hr,hi⟩ := hp x
    have hs := (complex_germ (a := fun y => f.val y - u y) hr hi).1
    have he := (smooth00_germ f x).self_of_nhds.sub hs
    apply he.congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by simp
  let v : ↥(forms X 0 0) := ⟨u,hu⟩
  refine ⟨v,Subtype.ext (funext fun x => ?_)⟩
  obtain ⟨f,hf,hr,hi⟩ := hp x
  have hz := (complex_germ (a := fun y => f.val y - u y) hr hi).2
  change dbar (dz ((f-v).val ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) 1 = 0 at hz
  rw [dd_at h (f-v) x x (mem_chart_source ℂ x),coeff_center,map_sub] at hz
  change (dd h f).val x - (dd h v).val x = 0 at hz
  exact (sub_eq_zero.mp hz).symm.trans hf

def realValue : ↥(forms X 0 0) →ₗ[ℝ] C(X,ℝ) where
  toFun f := ⟨fun x => (f.val x).re,continuous_re.comp (continuous00 f)⟩
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_smul' c f := ContinuousMap.ext fun x => Complex.smul_re c (f.val x)

def pairValue (p q : ℤ) (f g : ↥(forms X p q)) :
    (ℂ × ℂ) →ₗ[ℂ] ↥(forms X p q) :=
  (LinearMap.toSpanSingleton ℂ _ f).coprod (LinearMap.toSpanSingleton ℂ _ g)

theorem pair_apply (p q : ℤ) (f g : ↥(forms X p q)) (c : ℂ × ℂ) :
    pairValue p q f g c = c.1 • f + c.2 • g := rfl

theorem dependent_mod_dd [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : ComplexAtlas X) (α β : ↥(forms X 1 1)) :
    ∃ c : ℂ × ℂ, c ≠ 0 ∧ c.1 • α + c.2 • β ∈ LinearMap.range (dd h) := by
  choose f hf using local_potential h α
  choose g hg using local_potential h β
  let U := fun i => interior {y | (dd h (f i)).val y = α.val y ∧ (dd h (g i)).val y = β.val y}
  have hc (x : X) : ∃ i, x ∈ U i := ⟨x,mem_interior_iff_mem_nhds.mpr ((hf x).and (hg x))⟩
  let P := fun i => pairValue 0 0 (f i) (g i)
  let Q := fun i => (realValue (X := X)).comp ((P i).restrictScalars ℝ)
  have hd (c : ℂ × ℂ) (i y : X) (hy : y ∈ U i) :
      (dd h (P i c)).val y = (pairValue 1 1 α β c).val y := by
    have he : (dd h (f i)).val y = α.val y ∧ (dd h (g i)).val y = β.val y :=
      interior_subset hy
    dsimp only [P]
    rw [pair_apply,pair_apply,map_add,map_smul,map_smul]
    change c.1 • (dd h (f i)).val y + c.2 • (dd h (g i)).val y =
      c.1 • α.val y + c.2 • β.val y
    rw [he.1,he.2]
  have hs (c : ℂ × ℂ) (i j x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      HarmonicGerm x (fun y => Q i c y - Q j c y) := by
    apply gradient_harmonic_near h (P i c - P j c) x
    rw [map_sub]
    filter_upwards [isOpen_interior.mem_nhds hi,isOpen_interior.mem_nhds hj] with y h₁ h₂
    exact sub_eq_zero.mpr ((hd c i y h₁).trans (hd c j y h₂).symm)
  obtain ⟨d,sol⟩ := real_correction h U (fun _ => isOpen_interior) hc Q hs
  obtain ⟨c,hc',hr,hi⟩ := nonzero_pair d
  obtain ⟨v,hv⟩ := sol c hr
  obtain ⟨w,hw⟩ := sol (I • c) hi
  let u := fun y => -(v y : ℂ) + I * (w y : ℂ)
  refine ⟨c,hc',solve_germs h u (pairValue 1 1 α β c) ?_⟩
  intro x
  obtain ⟨i,hx⟩ := hc x
  refine ⟨P i c,hd c i x hx,?_,?_⟩
  · convert hv i x hx using 1
    funext y
    change ((P i c).val y - u y).re = ((P i c).val y).re + v y
    simp [u]
  · obtain ⟨F,hF,he⟩ := hw i x hx
    refine ⟨fun z => -F z,hF.neg,?_⟩
    filter_upwards [he] with y hy
    change ((P i (I • c)).val y).re + w y = _ at hy
    rw [map_smul] at hy
    change (I * (P i c).val y).re + w y = _ at hy
    rw [Complex.neg_re,← hy]
    simp [u]
    ring

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
