import NonlinearBKNMorphism.Algebra.LieTheory.RealFormDifferentialExtension
import NonlinearBKNMorphism.Algebra.LieTheory.SmoothSubgroupInclusion

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
Left translates of an operator coordinate chart give a real Lie group
atlas. Differentiating the conjugation identity twice identifies its
bracket with the commutator of the infinitesimal representation.
-/

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.CompactIntegration

universe u
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private def translateChart (c : OpenPartialHomeomorph H V) (a : H) :
    OpenPartialHomeomorph H V where
  toFun := fun b => c (a⁻¹ * b)
  invFun := fun x => a * c.symm x
  source := (fun b => a⁻¹ * b) ⁻¹' c.source
  target := c.target
  map_source' := by intro b hb; exact c.map_source hb
  map_target' := by
    intro x hx
    change a⁻¹ * (a * c.symm x) ∈ c.source
    rw [inv_mul_cancel_left]
    exact c.map_target hx
  left_inv' := by
    intro b hb
    change a * c.symm (c (a⁻¹ * b)) = b
    rw [c.left_inv (show a⁻¹ * b ∈ c.source from hb),mul_inv_cancel_left]
  right_inv' := by
    intro x hx
    change c (a⁻¹ * (a * c.symm x)) = x
    rw [inv_mul_cancel_left,c.right_inv hx]
  open_source := c.open_source.preimage (continuous_const.mul continuous_id)
  open_target := c.open_target
  continuousOn_toFun := by
    refine c.continuousOn.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro b hb
    exact hb
  continuousOn_invFun := continuousOn_const.mul c.symm.continuousOn

private def translatedAtlas (c : OpenPartialHomeomorph H V) (h : (1 : H) ∈ c.source) :
    ChartedSpace V H where
  atlas := range (translateChart c)
  chartAt := translateChart c
  mem_chart_source := by
    intro a
    change a⁻¹ * a ∈ c.source
    rw [inv_mul_cancel]
    exact h
  chart_mem_atlas := fun a => ⟨a,rfl⟩

private theorem compatibleCharts [ChartedSpace V H]
    (h : ∀ e ∈ atlas V H, ∀ f ∈ atlas V H, ∀ z ∈ e.target,
      e.symm z ∈ f.source → ContDiffAt ℝ ∞ (f ∘ e.symm) z) :
    IsManifold 𝓘(ℝ,V) ∞ H := by
  refine isManifold_of_contDiffOn 𝓘(ℝ,V) ∞ H ?_
  intro e f he hf z hz
  have hzf : z ∈ e.target ∧ e.symm z ∈ f.source := hz.1
  exact (h e he f hf z hzf.1 hzf.2).contDiffWithinAt

private theorem matrixBracket [ChartedSpace V H] (ρ : H →* A)
    (u : V → A) (θ : A → V) (j : A → A)
    (D : V →L[ℝ] A) (Q : A →L[ℝ] V) (hQ : ∀ x, Q (D x) = x)
    (u0 : u 0 = 1) (su : ContDiff ℝ ∞ u) (du : HasFDerivAt u D 0)
    (sj : ContDiff ℝ ∞ j) (hj : ∀ g, j (ρ g) = ρ (g⁻¹))
    (sθ : ContDiffAt ℝ ∞ θ 1) (hc0 : chartAt V (1 : H) 1 = 0)
    (coord : ∀ g, chartAt V (1 : H) g = θ (ρ g))
    (image : ∀ z ∈ (chartAt V (1 : H)).target,
      ρ ((chartAt V (1 : H)).symm z) = u z) :
    ∀ x y : V, D (tangentBracket ℝ V H x y) = D x * D y - D y * D x := by
  let c := chartAt V (1 : H)
  have c0 : c 1 = 0 := hc0
  have c1 : (1 : H) ∈ c.source := mem_chart_source V _
  have ht : (0 : V) ∈ c.target := by rw [← c0]; exact c.map_source c1
  have cs0 : c.symm 0 = 1 := by rw [← c0,c.left_inv c1]
  have near : ∀ᶠ z in 𝓝 (0 : V), ρ (c.symm z) = u z := by
    filter_upwards [c.open_target.mem_nhds ht] with z hz
    exact image z hz
  have im (g : H) (hg : g ∈ c.source) : u (c g) = ρ g := by
    have hi : ρ (c.symm (c g)) = u (c g) := image _ (c.map_source hg)
    rw [c.left_inv hg] at hi
    exact hi.symm
  let m : A →L[ℝ] A →L[ℝ] A := ContinuousLinearMap.mul ℝ A
  let C : V → V → V := fun x z => c (c.symm x * c.symm z * (c.symm x)⁻¹)
  let ad : V → V →L[ℝ] V := fun x => fderiv ℝ (C x) 0
  have act (x y : V) :
      D (ad x y) = ρ (c.symm x) * D y * ρ ((c.symm x)⁻¹) := by
    let g := c.symm x
    let R : A →L[ℝ] A := (m.flip (ρ (g⁻¹))).comp (m (ρ g))
    have r0 : R (u 0) = 1 := by
      rw [u0]
      change ρ g * 1 * ρ (g⁻¹) = 1
      rw [mul_one,← map_mul,mul_inv_cancel,map_one]
    have sr : ContDiffAt ℝ ∞ θ (R (u 0)) := by rw [r0]; exact sθ
    have sc : ContDiffAt ℝ ∞ (C x) 0 := by
      refine (sr.comp 0 (R.contDiff.contDiffAt.comp 0 su.contDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [near] with z hz
      change c (g * c.symm z * g⁻¹) = θ (ρ g * u z * ρ (g⁻¹))
      rw [show c (g * c.symm z * g⁻¹) = θ (ρ (g * c.symm z * g⁻¹)) from coord _,
        map_mul,map_mul,hz]
    have dz : C x 0 = 0 := by
      change c (g * c.symm 0 * g⁻¹) = 0
      rw [cs0,mul_one,mul_inv_cancel,c0]
    have stay : ∀ᶠ z in 𝓝 (0 : V), g * c.symm z * g⁻¹ ∈ c.source := by
      have cg : ContinuousAt (fun z => g * c.symm z * g⁻¹) 0 :=
        (continuousAt_const.mul (c.symm.continuousAt ht)).mul continuousAt_const
      apply cg.preimage_mem_nhds
      change c.source ∈ 𝓝 (g * c.symm 0 * g⁻¹)
      rw [cs0,mul_one,mul_inv_cancel]
      exact c.open_source.mem_nhds c1
    have du' : HasFDerivAt u D (C x 0) := by rw [dz]; exact du
    have dc : HasFDerivAt (C x) (ad x) 0 :=
      (sc.differentiableAt (by decide)).hasFDerivAt
    have dp : HasFDerivAt (R ∘ u) (D.comp (ad x)) 0 := by
      refine (du'.comp 0 dc).congr_of_eventuallyEq ?_
      filter_upwards [stay,near] with z hs hz
      change ρ g * u z * ρ (g⁻¹) = u (c (g * c.symm z * g⁻¹))
      rw [im _ hs,map_mul,map_mul,hz]
    exact congrArg (fun L : V →L[ℝ] A => L y) (dp.unique (R.hasFDerivAt.comp 0 du))
  have da : DifferentiableAt ℝ ad 0 := by
    have dl : DifferentiableAt ℝ (fun z => m (u z)) 0 :=
      m.differentiableAt.comp 0 du.differentiableAt
    have dr : DifferentiableAt ℝ (fun z => m.flip (j (u z))) 0 :=
      m.flip.differentiableAt.comp 0
        ((sj.contDiffAt.differentiableAt (by decide)).comp 0 du.differentiableAt)
    have dq : DifferentiableAt ℝ (fun _ : V => Q) 0 := differentiableAt_const _
    have dd : DifferentiableAt ℝ (fun _ : V => D) 0 := differentiableAt_const _
    have dh := dq.clm_comp (dr.clm_comp (dl.clm_comp dd))
    refine (dh.hasFDerivAt.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [near] with z hz
    apply ContinuousLinearMap.ext
    intro y
    change ad z y = Q (u z * D y * j (u z))
    rw [← hz,hj,← act z y,hQ]
  let S := fderiv ℝ ad (0 : V)
  have br : tangentBracket ℝ V H = S := by
    change fderiv ℝ (fun z => fderiv ℝ (C z) (c 1)) (c 1) = S
    rw [c0] <;> rfl
  intro x y
  let ev : (V →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).flip y
  have d0 : HasFDerivAt (fun z => D (ad z y)) (D.comp (ev.comp S)) 0 :=
    D.hasFDerivAt.comp 0 (ev.hasFDerivAt.comp 0 da.hasFDerivAt)
  have d1 := (m.hasFDerivAt.comp (0 : V) d0).clm_apply du
  have d2 := (m.flip (D y)).hasFDerivAt.comp (0 : V) du
  have he : (fun z => u z * D y) =ᶠ[𝓝 (0 : V)] (fun z => D (ad z y) * u z) := by
    filter_upwards [near] with z hz
    rw [act,← hz,mul_assoc (ρ (c.symm z) * D y),← map_mul,inv_mul_cancel,map_one,mul_one]
  have h := congrArg (fun L : V →L[ℝ] A => L x)
    ((d1.congr_of_eventuallyEq he).unique d2)
  first
  | change D (ad 0 y) * D x + D (S x y) * u 0 = D x * D y at h
  | change D (S x y) * u 0 + D (ad 0 y) * D x = D x * D y at h
  rw [act 0 y,cs0,inv_one,map_one,one_mul,mul_one,u0,mul_one] at h
  rw [br,eq_sub_iff_add_eq]
  first | exact h | exact (add_comm _ _).trans h

/-- The coordinate inverse is the smooth ambient parameterization `u` after
application of the homomorphism. Its derivative is the map `D`. -/
theorem matrixSubgroupAtlas (ρ : H →* A) (c : OpenPartialHomeomorph H V)
    (h1 : (1 : H) ∈ c.source) (hc0 : c 1 = 0)
    (u : V → A) (θ : A → V) (j : A → A)
    (D : V →L[ℝ] A) (Q : A →L[ℝ] V) (hQ : ∀ x, Q (D x) = x)
    (u0 : u 0 = 1) (su : ContDiff ℝ ∞ u) (du : HasFDerivAt u D 0)
    (sj : ContDiff ℝ ∞ j) (hj : ∀ g, j (ρ g) = ρ (g⁻¹))
    (hc : ∀ g, c g = θ (ρ g))
    (reg : ∀ g ∈ c.source, ContDiffAt ℝ ∞ θ (ρ g))
    (img : ∀ z ∈ c.target, ρ (c.symm z) = u z) :
    ∃ a : ChartedSpace V H,
      letI : ChartedSpace V H := a
      LieGroup 𝓘(ℝ,V) ∞ H ∧
      (∀ g : H, chartAt V g g = 0) ∧
      (∀ (g : H) z, (chartAt V g).symm z = g * (chartAt V (1 : H)).symm z) ∧
      (∀ᶠ z in 𝓝 (0 : V), ρ ((chartAt V (1 : H)).symm z) = u z) ∧
      ∀ x y : V, D (tangentBracket ℝ V H x y) = D x * D y - D y * D x := by
  letI : ChartedSpace V H := translatedAtlas c h1
  have center (a : H) : chartAt V a a = 0 := by
    change c (a⁻¹ * a) = 0
    rw [inv_mul_cancel,hc0]
  have tr (a : H) (z : V) :
      (chartAt V a).symm z = a * (chartAt V (1 : H)).symm z := by
    change a * c.symm z = a * (1 * c.symm z)
    rw [one_mul]
  have readCoord {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (a : H) (f : X → H) (x : X) (hx : f x ∈ (chartAt V a).source)
      (hs : ContDiffAt ℝ ∞ (fun z => ρ (f z)) x) :
      ContDiffAt ℝ ∞ (fun z => chartAt V a (f z)) x := by
    have hθ := reg (a⁻¹ * f x) hx
    rw [map_mul] at hθ
    have hm : ContDiffAt ℝ ∞ (fun z => ρ (a⁻¹) * ρ (f z)) x := contDiffAt_const.mul hs
    have he : (fun z => chartAt V a (f z)) = θ ∘ (fun z => ρ (a⁻¹) * ρ (f z)) := by
      funext z
      change c (a⁻¹ * f z) = θ (ρ (a⁻¹) * ρ (f z))
      rw [hc,map_mul]
    rw [he]
    exact hθ.comp x hm
  have writeCoord (a : H) (x : V) (hx : x ∈ (chartAt V a).target) :
      ContDiffAt ℝ ∞ (fun z => ρ ((chartAt V a).symm z)) x := by
    have h : ContDiffAt ℝ ∞ (fun z => ρ a * u z) x := contDiffAt_const.mul su.contDiffAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds (show x ∈ c.target from hx)] with z hz
    change ρ (a * c.symm z) = ρ a * u z
    rw [map_mul,img z hz]
  have man : IsManifold 𝓘(ℝ,V) ∞ H := by
    apply compatibleCharts
    intro e he f hf z hz hz'
    obtain ⟨a,rfl⟩ := (show e ∈ range (translateChart c) from he)
    obtain ⟨b,rfl⟩ := (show f ∈ range (translateChart c) from hf)
    exact readCoord b (chartAt V a).symm z hz' (writeCoord a z hz)
  have hm : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,V))) 𝓘(ℝ,V) ∞
      (fun p : H × H => p.1 * p.2) := by
    intro p
    let f : V × V → H := fun z => (chartAt V p.1).symm z.1 * (chartAt V p.2).symm z.2
    let x := (chartAt V p.1 p.1,chartAt V p.2 p.2)
    have h1' := mem_chart_source V p.1
    have h2' := mem_chart_source V p.2
    have eq : f x = p.1 * p.2 := by
      dsimp only [f,x]
      rw [(chartAt V p.1).left_inv h1',(chartAt V p.2).left_inv h2']
    have hx : f x ∈ (chartAt V (p.1 * p.2)).source := by
      rw [eq]
      exact mem_chart_source V _
    have hs : ContDiffAt ℝ ∞ (fun z => ρ (f z)) x := by
      simp only [f,map_mul]
      exact ((writeCoord p.1 _ ((chartAt V p.1).map_source h1')).comp x contDiffAt_fst).mul
        ((writeCoord p.2 _ ((chartAt V p.2).map_source h2')).comp x contDiffAt_snd)
    rw [contMDiffAt_iff]
    exact ⟨continuous_mul.continuousAt,(readCoord _ f x hx hs).contDiffWithinAt⟩
  have hi : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun a : H => a⁻¹) := by
    intro a
    let f : V → H := fun z => ((chartAt V a).symm z)⁻¹
    let x := chartAt V a a
    have ha := mem_chart_source V a
    have hx : f x ∈ (chartAt V (a⁻¹)).source := by
      dsimp only [f,x]
      rw [(chartAt V a).left_inv ha]
      exact mem_chart_source V _
    have hs : ContDiffAt ℝ ∞ (fun z => ρ (f z)) x := by
      have eq : (fun z => ρ (f z)) = fun z => j (ρ ((chartAt V a).symm z)) :=
        funext fun _ => (hj _).symm
      rw [eq]
      exact sj.contDiffAt.comp x (writeCoord a x ((chartAt V a).map_source ha))
    rw [contMDiffAt_iff]
    exact ⟨continuous_inv.continuousAt,(readCoord _ f x hx hs).contDiffWithinAt⟩
  have hLie : LieGroup 𝓘(ℝ,V) ∞ H := by
    letI : IsManifold 𝓘(ℝ,V) ∞ H := man
    letI : ContMDiffMul 𝓘(ℝ,V) ∞ H := ⟨hm⟩
    exact ⟨hi⟩
  have ci (g : H) : chartAt V (1 : H) g = θ (ρ g) := by
    change c ((1 : H)⁻¹ * g) = θ (ρ g)
    rw [inv_one,one_mul,hc]
  have ii (z : V) (hz : z ∈ (chartAt V (1 : H)).target) :
      ρ ((chartAt V (1 : H)).symm z) = u z := by
    change ρ (1 * c.symm z) = u z
    rw [one_mul]
    exact img _ hz
  have ht : (0 : V) ∈ (chartAt V (1 : H)).target := by
    rw [← center (1 : H)]
    exact (chartAt V (1 : H)).map_source (mem_chart_source V _)
  have sθ : ContDiffAt ℝ ∞ θ 1 := by simpa only [map_one] using reg 1 h1
  refine ⟨translatedAtlas c h1,hLie,center,tr,?_,
    matrixBracket ρ u θ j D Q hQ u0 su du sj hj sθ (center 1) ci ii⟩
  filter_upwards [(chartAt V (1 : H)).open_target.mem_nhds ht] with z hz
  exact ii z hz

end ComplexFiberBundle.Algebra.LieGroups.CompactIntegration
end