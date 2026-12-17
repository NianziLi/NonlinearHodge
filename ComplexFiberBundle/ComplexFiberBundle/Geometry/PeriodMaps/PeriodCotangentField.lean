import ComplexFiberBundle.Geometry.PeriodMaps.PeriodVerticalHiggs

/-! The descended vector field in intrinsic relative cotangent coordinates. -/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
namespace ComplexFiberBundle.Geometry.PeriodMaps
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

/-- Pull the last argument of the chart back through the polarization. -/
def theta (i : Sheet V) (w : (E × D k) × Cov k) (ξ : E) : (E × D k) × Cov k :=
  ((0, (V.ch i.id).ks w.1.1 (V.localBackward i w).2 ξ), 0)

theorem theta_forward (i : Sheet V) (z : (E × D k) × D k) (ξ : E) :
    theta V i (V.localForward i z) ξ = ((0, (V.ch i.id).ks z.1.1 z.2 ξ), 0) := by
  simp [theta,localForward,localBackward]

theorem theta_hol [FiniteDimensional ℂ E] (i : Sheet V) {w : (E × D k) × Cov k}
    (hw : w ∈ (V.cotangentAtlas.chart i).target) (ξ : E) :
    DifferentiableAt ℂ (fun u : ((E × D k) × Cov k) × E => theta V i u.1 u.2) (w,ξ) := by
  have hx := ((V.ch i.id).target_iff w.1).mp (i.chart.1 hw)
  have hks := (V.ch i.id).ks_hol hx (V.localBackward i w).2 ξ
  have hI : DifferentiableAt ℂ (fun u : ((E × D k) × Cov k) × E => u) (w,ξ) :=
    differentiableAt_id
  have hp : DifferentiableAt ℂ
      (fun u : ((E × D k) × Cov k) × E => ((u.1.1.1,(V.localBackward i u.1).2),u.2)) (w,ξ) :=
    (hI.fst.fst.fst.prodMk
      (((V.backward_hol i (z := w) hw).comp (w,ξ) hI.fst).snd)).prodMk
        hI.snd
  exact ((differentiableAt_const (0 : E)).prodMk (hks.comp (w,ξ) hp)).prodMk
    (differentiableAt_const (0 : Cov k))

theorem theta_commute (i : Sheet V) (w : (E × D k) × Cov k) (ξ η : E) :
    fderiv ℂ (fun u => theta V i u η) w (theta V i w ξ) = 0 := by
  let g : D k → (E × D k) × Cov k := fun b => ((w.1.1,b),w.2)
  have hg : HasFDerivAt g
      (((0 : D k →L[ℂ] E).prod (ContinuousLinearMap.id ℂ (D k))).prod
        (0 : D k →L[ℂ] Cov k)) w.1.2 :=
    ((hasFDerivAt_const w.1.1 w.1.2).prodMk (hasFDerivAt_id w.1.2)).prodMk
      (hasFDerivAt_const w.2 w.1.2)
  by_cases h : DifferentiableAt ℂ (fun u => theta V i u η) w
  · have h' := (h.hasFDerivAt.comp w.1.2 hg).fderiv
    have h₀ : fderiv ℂ ((fun u => theta V i u η) ∘ g) w.1.2 = 0 :=
      (hasFDerivAt_const (theta V i w η) w.1.2).fderiv
    have e := congrArg (fun L : D k →L[ℂ] _ => L ((V.ch i.id).ks w.1.1
      (V.localBackward i w).2 ξ)) (h'.symm.trans h₀)
    simpa [theta] using e
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

theorem theta_push (i : Sheet V) {z : (E × D k) × D k}
    (hz : z ∈ (V.productAtlas.chart i).target) (ξ : E) :
    fderiv ℂ (V.localForward i) z (productKS V i z ξ) = theta V i (V.localForward i z) ξ := by
  have h : (fun v => V.cotangentAtlas.chart i
      (V.cotangentEquiv ((V.productAtlas.chart i).symm v))) =ᶠ[𝓝 z] V.localForward i := by
    filter_upwards [(V.productAtlas.target_open i).eventually_mem hz] with y hy
    exact (V.forward_expr i _ (i.e.map_target hy)).trans
      (congrArg (V.localForward i) ((V.productAtlas.chart i).right_inv hy))
  rw [← h.fderiv_eq,theta_forward]
  exact cotangentKS_apply V i hz ξ

theorem theta_change (i j : Sheet V) {w : (E × D k) × Cov k}
    (hw : w ∈ (V.cotangentAtlas.chart i).target)
    (hj : (V.cotangentAtlas.chart i).symm w ∈ (V.cotangentAtlas.chart j).source) (ξ : E) :
    fderiv ℂ (fun u => V.cotangentAtlas.chart j ((V.cotangentAtlas.chart i).symm u)) w
        (theta V i w ξ) =
      theta V j (V.cotangentAtlas.chart j ((V.cotangentAtlas.chart i).symm w))
        (fderiv ℂ (fun x => (V.ch j.id).base ((V.ch i.id).base.symm x)) w.1.1 ξ) := by
  let z := V.localBackward i w
  let a := fun u => V.cotangentAtlas.chart j ((V.cotangentAtlas.chart i).symm u)
  let g := fun u => V.productAtlas.chart j ((V.productAtlas.chart i).symm u)
  have eq : V.localForward i z = w := by simp [z,localForward,localBackward]
  have hz : z ∈ (V.productAtlas.chart i).target := hw
  have hsrc : (V.productAtlas.chart i).symm z ∈ (V.productAtlas.chart j).source := hj
  have hg : DifferentiableAt ℂ g z := V.productAtlas.hol i j z hz hsrc
  have ha : DifferentiableAt ℂ a (V.localForward i z) := by
    rw [eq]
    exact V.cotangentAtlas.hol i j w hw hj
  have he : a ∘ V.localForward i =ᶠ[𝓝 z] V.localForward j ∘ g := by
    have hn : ∀ᶠ y in 𝓝 z, y.1 ∈ (i.e.symm.trans j.e).source :=
      continuous_fst.continuousAt.eventually_mem
        ((i.e.symm.trans j.e).open_source.mem_nhds ⟨hw,hj⟩)
    filter_upwards [hn] with y hy
    let x := (V.productAtlas.chart i).symm y
    have he₁ : V.dualChart i (V.cotangentEquiv x) = V.localForward i y :=
      (V.forward_expr i x (i.e.map_target hy.1)).trans
        (congrArg (V.localForward i) ((V.productAtlas.chart i).right_inv hy.1))
    change V.dualChart j ((V.dualChart i).symm (V.localForward i y)) =
      V.localForward j (V.productAtlas.chart j x)
    rw [← he₁,(V.dualChart i).left_inv (i.e.map_target hy.1)]
    exact V.forward_expr j x hy.2
  have ht : g z ∈ (V.productAtlas.chart j).target := (V.productAtlas.chart j).map_source hsrc
  have hder : fderiv ℂ (a ∘ V.localForward i) z = fderiv ℂ (V.localForward j ∘ g) z := he.fderiv_eq
  rw [fderiv_comp z ha (V.forward_hol i (z := z) hz),fderiv_comp z (V.forward_hol j (z := g z) ht) hg] at hder
  have h := congrArg (fun L : (E × D k) × D k →L[ℂ] _ => L (productKS V i z ξ)) hder
  have h₀ : a (V.localForward i z) = V.localForward j (g z) := he.eq_of_nhds
  have ht' : fderiv ℂ g z (productKS V i z ξ) =
      productKS V j (g z) (fderiv ℂ (fun x => (V.ch j.id).base ((V.ch i.id).base.symm x)) w.1.1 ξ) :=
    productKS_change V i j hz hsrc ξ
  simp only [ContinuousLinearMap.comp_apply,theta_push V i hz,ht',theta_push V j ht,← h₀,eq] at h
  exact h

end ComplexFiberBundle.Geometry.PeriodMaps
end
