import NonlinearBKNMorphism.Algebra.LieTheory.OperatorChartTopology
import NonlinearBKNMorphism.Algebra.LieTheory.OrbitManifoldBracket

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
The translated charts make the covering group a complex Lie group.
In the identity chart the left-invariant field belonging to x has the
expression P (u(z) B(x)). Differentiating this expression identifies the
actual group Lie bracket with the given bracket.
-/

noncomputable section
open Set Filter Topology ChartedSpace IsManifold VectorField
open scoped Manifold ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration

universe u
variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

private theorem inverseTransition (a b : OpenPartialHomeomorph H E) (x y : E)
    (hx : x ∈ a.target) (hy : y ∈ b.target) (eq : a.symm x = b.symm y)
    (df : DifferentiableAt ℂ (fun z => b (a.symm z)) x)
    (dg : DifferentiableAt ℂ (fun z => a (b.symm z)) y) :
    (fderiv ℂ (fun z => b (a.symm z)) x).inverse =
      fderiv ℂ (fun z => a (b.symm z)) y := by
  let f := fun z => b (a.symm z)
  let g := fun z => a (b.symm z)
  have fx : f x = y := by dsimp only [f]; rw [eq,b.right_inv hy]
  have gy : g y = x := by dsimp only [g]; rw [← eq,a.right_inv hx]
  have l : g ∘ f =ᶠ[𝓝 x] id := by
    have h : a.symm x ∈ b.source := by rw [eq]; exact b.map_target hy
    filter_upwards [a.open_target.mem_nhds hx,
      (a.symm.continuousAt hx) (b.open_source.mem_nhds h)] with z hz hz'
    exact (congrArg a (b.left_inv hz')).trans (a.right_inv hz)
  have r : f ∘ g =ᶠ[𝓝 y] id := by
    have h : b.symm y ∈ a.source := by rw [← eq]; exact a.map_target hx
    filter_upwards [b.open_target.mem_nhds hy,
      (b.symm.continuousAt hy) (a.open_source.mem_nhds h)] with z hz hz'
    exact (congrArg b (a.left_inv hz')).trans (b.right_inv hz)
  have dfx : HasFDerivAt f (fderiv ℂ f x) (g y) := by rw [gy]; exact df.hasFDerivAt
  have dgy : HasFDerivAt g (fderiv ℂ g y) (f x) := by rw [fx]; exact dg.hasFDerivAt
  have hl := (dgy.comp x df.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq l)
  have hr := (dfx.comp y dg.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) y).congr_of_eventuallyEq r)
  let e : E ≃L[ℂ] E := {
    toFun := fderiv ℂ f x
    invFun := fderiv ℂ g y
    map_add' := map_add _
    map_smul' := map_smul _
    left_inv := fun z => DFunLike.congr_fun hl z
    right_inv := fun z => DFunLike.congr_fun hr z
    continuous_toFun := (fderiv ℂ f x).continuous
    continuous_invFun := (fderiv ℂ g y).continuous }
  change (e : E →L[ℂ] E).inverse = (e.symm : E →L[ℂ] E)
  simp

private theorem derivativeInChart {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E X] [ChartedSpace E Y] {f : X → Y} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ f x) :
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) f x : E →L[ℂ] E) =
      fderiv ℂ (fun z => chartAt E (f x) (f ((chartAt E x).symm z))) (chartAt E x x) := by
  rw [mfderiv,if_pos (hf.mdifferentiableAt (by simp))]
  change fderivWithin ℂ (fun z => chartAt E (f x) (f ((chartAt E x).symm z)))
    (range (id : E → E)) (chartAt E x x) = _
  rw [range_id,fderivWithin_univ]

private theorem bracketInChart [CompleteSpace E] [ChartedSpace E H]
    [LieGroup 𝓘(ℂ,E) ⊤ H] [LieGroup 𝓘(ℂ,E) ∞ H]
    (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E)
    (hp : ∀ x, P (B x) = x)
    (leib : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (ρ : H →* COp E) (u : E → COp E) (du : HasFDerivAt u B 0)
    (center : ∀ g : H, chartAt E g g = 0)
    (tr : ∀ (g : H) z, (chartAt E g).symm z = g * (chartAt E (1 : H)).symm z)
    (common : ∀ (g : H) z, z ∈ (chartAt E g).target ↔ z ∈ (chartAt E (1 : H)).target)
    (read : ∀ g ∈ (chartAt E (1 : H)).source, chartAt E (1 : H) g = P (ρ g - 1))
    (write : ∀ z ∈ (chartAt E (1 : H)).target,
      ρ ((chartAt E (1 : H)).symm z) = u z)
    (coord : ∀ (a b : H) z, z ∈ (chartAt E a).target →
      (chartAt E a).symm z ∈ (chartAt E b).source →
      ContDiffAt ℂ ⊤ (fun w => chartAt E b ((chartAt E a).symm w)) z) :
    ∀ x y : GroupLieAlgebra 𝓘(ℂ,E) H, B x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ,E) H) := by
  let c := chartAt E (1 : H)
  let d : E → H := c.symm
  have h0 : (0 : E) ∈ c.target := by
    have h := c.map_source (mem_chart_source E (1 : H))
    rw [show c 1 = 0 from center 1] at h
    exact h
  have d0 : d 0 = 1 := by
    change c.symm 0 = 1
    rw [← show c 1 = 0 from center 1,c.left_inv (mem_chart_source E (1 : H))]
  have u0 : u 0 = 1 := by
    have h : ρ (d 0) = u 0 := write 0 h0
    rw [d0,map_one] at h
    exact h.symm
  have cd (z : E) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ d z := by
    rw [contMDiffAt_iff]
    exact ⟨c.symm.continuousAt hz,
      (coord 1 (d z) z hz (mem_chart_source E (d z))).contDiffWithinAt⟩
  have dd : (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) d 0 : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E := by
    rw [derivativeInChart (cd 0 h0)]
    change fderiv ℂ (fun z => chartAt E (d 0) (d z)) 0 = _
    rw [d0]
    have he : (fun z => chartAt E (1 : H) (d z)) =ᶠ[𝓝 (0 : E)] id := by
      filter_upwards [c.open_target.mem_nhds h0] with z hz
      exact c.right_inv hz
    exact he.fderiv_eq.trans (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).fderiv
  have translateD (g : H) :
      (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x => g * x) 1 : E →L[ℂ] E) =
        ContinuousLinearMap.id ℂ E := by
    have h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun x => g * x) 1 :=
      contMDiffAt_const.mul contMDiffAt_id
    rw [derivativeInChart h,center]
    change fderiv ℂ (fun z => chartAt E (g * 1) (g * d z)) 0 = _
    rw [mul_one]
    have he : (fun z => chartAt E g (g * d z)) =ᶠ[𝓝 (0 : E)] id := by
      filter_upwards [c.open_target.mem_nhds h0] with z hz
      change chartAt E g (g * (chartAt E (1 : H)).symm z) = z
      rw [← tr]
      exact (chartAt E g).right_inv ((common g z).mpr hz)
    exact he.fderiv_eq.trans (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).fderiv
  have field (ξ : GroupLieAlgebra 𝓘(ℂ,E) H) (g : H) :
      (mulInvariantVectorField ξ g : E) = ξ := by
    change mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x => g * x) 1 ξ = _
    rw [translateD]
    rfl
  let m := ContinuousLinearMap.compL ℂ E E E
  let W := fun ξ z : E => P (u z * B ξ)
  have pull (ξ : GroupLieAlgebra 𝓘(ℂ,E) H) :
      mpullback 𝓘(ℂ,E) 𝓘(ℂ,E) d (mulInvariantVectorField ξ) =ᶠ[𝓝 (0 : E)] W ξ := by
    filter_upwards [c.open_target.mem_nhds h0] with z hz
    let a := chartAt E (d z)
    have az : d z ∈ a.source := mem_chart_source E _
    have ha : (0 : E) ∈ a.target := (common (d z) 0).mpr h0
    have a0 : a.symm 0 = d z := by
      rw [← show a (d z) = 0 from center _,a.left_inv az]
    have hz' : a.symm 0 ∈ c.source := by rw [a0]; exact c.map_target hz
    have qd : HasFDerivAt (fun w => c (a.symm w))
        (P.comp ((m (ρ (d z))).comp B)) 0 := by
      have h : HasFDerivAt (fun w => P (ρ (d z) * u w - 1))
          (P.comp ((m (ρ (d z))).comp B)) 0 :=
        P.hasFDerivAt.comp 0 (((m (ρ (d z))).hasFDerivAt.comp 0 du).sub_const 1)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [c.open_target.mem_nhds h0,
        (a.symm.continuousAt ha) (c.open_source.mem_nhds hz')] with w hw hw'
      change chartAt E (1 : H) ((chartAt E (d z)).symm w) = P (ρ (d z) * u w - 1)
      rw [read _ hw',tr,map_mul,write w hw]
    have inv := inverseTransition c a z 0 hz ha a0.symm
      ((coord 1 (d z) z hz az).differentiableAt (by simp)) qd.differentiableAt
    rw [mpullback_apply,derivativeInChart (cd z hz)]
    change (fderiv ℂ (fun w => a (c.symm w)) z).inverse
      (mulInvariantVectorField ξ (d z)) = W ξ z
    rw [inv,qd.fderiv]
    change P (ρ (d z) * B (mulInvariantVectorField ξ (d z))) = P (u z * B ξ)
    rw [field]
    have hzρ : ρ (d z) = u z := write z hz
    rw [hzρ]
  have w0 (x : E) : W x 0 = x := by
    change P (u 0 * B x) = x
    rw [u0,one_mul,hp]
  have dw (x : E) : HasFDerivAt (W x) (P.comp ((m.flip (B x)).comp B)) 0 :=
    P.hasFDerivAt.comp 0 ((m.flip (B x)).hasFDerivAt.comp 0 du)
  have comm (x y : E) : B (B x y) = B x * B y - B y * B x := by
    apply ContinuousLinearMap.ext
    intro z
    change B (B x y) z = B x (B y z) - B y (B x z)
    exact eq_sub_iff_add_eq.mpr (leib x y z).symm
  have br (x y : E) : lieBracket ℂ (W x) (W y) 0 = B x y := by
    change fderiv ℂ (W y) 0 (W x 0) - fderiv ℂ (W x) 0 (W y 0) = _
    rw [(dw y).fderiv,(dw x).fderiv,w0,w0]
    change P (B x * B y) - P (B y * B x) = B x y
    rw [← map_sub,← comm,hp]
  intro ξ η
  have hξ := mdifferentiableAt_mulInvariantVectorField (g := d 0) ξ
  have hη := mdifferentiableAt_mulInvariantVectorField (g := d 0) η
  have h := mpullback_mlieBracket hξ hη (cd 0 h0) le_top
  have h' := (pull ξ).mlieBracket_vectorField_eq (pull η)
  have model (V W : E → E) : mlieBracket 𝓘(ℂ,E) V W = lieBracket ℂ V W := by
    erw [← mlieBracketWithin_univ,mlieBracketWithin_eq_lieBracketWithin,lieBracketWithin_univ]
  rw [h',model,mpullback_apply,dd] at h
  let w : E := mlieBracket 𝓘(ℂ,E) (mulInvariantVectorField ξ) (mulInvariantVectorField η) (d 0)
  have hh : (ContinuousLinearMap.id ℂ E).inverse w = lieBracket ℂ (W ξ) (W η) 0 := h
  rw [ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply] at hh
  rw [← br ξ η,GroupLieAlgebra.bracket_def,← hh]
  exact congrArg (mlieBracket 𝓘(ℂ,E) (mulInvariantVectorField ξ) (mulInvariantVectorField η)) d0

/-- The complex Lie group atlas from local operator coordinates, including
its bracket in the identity tangent space. -/
theorem operatorLieGroup [FiniteDimensional ℂ E] [T2Space H]
    (B : E →L[ℂ] COp E) (P : COp E →L[ℂ] E)
    (hp : ∀ x, P (B x) = x)
    (leib : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (C : OperatorChart B P H) :
    ∃ a : ChartedSpace E H,
      letI := a
      ∃ lg : LieGroup 𝓘(ℂ,E) ⊤ H,
        letI := lg
        letI : LieGroup 𝓘(ℂ,E) ∞ H := inferInstance
        letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
        ∀ x y : GroupLieAlgebra 𝓘(ℂ,E) H, B x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ,E) H) := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let c := C.chart
  let ρ := C.rep
  letI : ChartedSpace E H := {
    atlas := range (leftChart c)
    chartAt := leftChart c
    mem_chart_source := fun a => leftChartMem c C.mem a
    chart_mem_atlas := fun a => mem_range_self a }
  have target (a : H) (z : E) : z ∈ (chartAt E a).target ↔ z ∈ c.target :=
    ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
  have center (a : H) : chartAt E a a = 0 := by
    change c (a⁻¹ * a) = 0
    rw [inv_mul_cancel,C.read _ C.mem,map_one,sub_self,map_zero]
  have tr (a : H) (z : E) :
      (chartAt E a).symm z = a * (chartAt E (1 : H)).symm z := by
    change a * c.symm z = a * (1 * c.symm z)
    rw [one_mul]
  have readCoord {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
      (a : H) (f : X → H) (x : X) (hx : f x ∈ (chartAt E a).source)
      (cf : ContinuousAt f x) (hs : ContDiffAt ℂ ⊤ (fun z => ρ (f z)) x) :
      ContDiffAt ℂ ⊤ (fun z => chartAt E a (f z)) x := by
    have h : ContDiffAt ℂ ⊤ (fun z => P (ρ (a⁻¹) * ρ (f z) - 1)) x :=
      P.contDiff.contDiffAt.comp x ((contDiffAt_const.mul hs).sub contDiffAt_const)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [cf ((chartAt E a).open_source.mem_nhds hx)] with z hz
    have hz' : a⁻¹ * f z ∈ c.source := hz.2
    change c (a⁻¹ * f z) = P (ρ (a⁻¹) * ρ (f z) - 1)
    rw [C.read _ hz',map_mul]
  have writeCoord (a : H) (x : E) (hx : x ∈ (chartAt E a).target) :
      ContDiffAt ℂ ⊤ (fun z => ρ ((chartAt E a).symm z)) x ∧
      ContDiffAt ℂ ⊤ (fun z => ρ (((chartAt E a).symm z)⁻¹)) x := by
    have ht := (target a x).mp hx
    obtain ⟨su,sv,_,_⟩ := C.write x ht
    have u : ContDiffAt ℂ ⊤ (fun z => ρ a * C.u z) x := contDiffAt_const.mul su
    have v : ContDiffAt ℂ ⊤ (fun z => C.v z * ρ (a⁻¹)) x := sv.mul contDiffAt_const
    constructor
    · refine u.congr_of_eventuallyEq ?_
      filter_upwards [c.open_target.mem_nhds ht] with z hz
      change ρ (a * c.symm z) = ρ a * C.u z
      rw [map_mul,(C.write z hz).2.2.1]
    · refine v.congr_of_eventuallyEq ?_
      filter_upwards [c.open_target.mem_nhds ht] with z hz
      change ρ ((a * c.symm z)⁻¹) = C.v z * ρ (a⁻¹)
      rw [mul_inv_rev,map_mul,(C.write z hz).2.2.2]
  have coord (a b : H) (z : E) (hz : z ∈ (chartAt E a).target)
      (hz' : (chartAt E a).symm z ∈ (chartAt E b).source) :
      ContDiffAt ℂ ⊤ (fun w => chartAt E b ((chartAt E a).symm w)) z :=
    readCoord b (chartAt E a).symm z hz' ((chartAt E a).symm.continuousAt hz)
      (writeCoord a z hz).1
  have transition (e f : OpenPartialHomeomorph H E) (he : e ∈ atlas E H)
      (hf : f ∈ atlas E H) (z : E) (hz : z ∈ e.target) (hz' : e.symm z ∈ f.source) :
      ContDiffAt ℂ ⊤ (fun w => f (e.symm w)) z := by
    obtain ⟨a,rfl⟩ := (show e ∈ range (leftChart c) from he)
    obtain ⟨b,rfl⟩ := (show f ∈ range (leftChart c) from hf)
    exact coord a b z hz hz'
  have switch (e f : OpenPartialHomeomorph H E) (he : e ∈ atlas E H)
      (hf : f ∈ atlas E H) : e.symm.trans f ∈ contDiffGroupoid ⊤ 𝓘(ℂ,E) := by
    constructor
    · intro z hz
      exact (transition e f he hf z hz.1.1 hz.1.2).contDiffWithinAt
    · intro z hz
      exact (transition f e hf he z hz.1.1 hz.1.2).contDiffWithinAt
  have man : IsManifold 𝓘(ℂ,E) ⊤ H := by
    first
    | exact { compatible := by intros; apply switch <;> assumption }
    | constructor; constructor; intros; apply switch <;> assumption
  letI : IsManifold 𝓘(ℂ,E) ⊤ H := man
  have hm : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ⊤
      (fun p : H × H => p.1 * p.2) := by
    intro p
    let f := fun z : E × E => (chartAt E p.1).symm z.1 * (chartAt E p.2).symm z.2
    let x := (chartAt E p.1 p.1,chartAt E p.2 p.2)
    have h₁ := mem_chart_source E p.1
    have h₂ := mem_chart_source E p.2
    have t₁ := (chartAt E p.1).map_source h₁
    have t₂ := (chartAt E p.2).map_source h₂
    have hx : f x ∈ (chartAt E (p.1 * p.2)).source := by
      dsimp only [f,x]
      rw [(chartAt E p.1).left_inv h₁,(chartAt E p.2).left_inv h₂]
      exact mem_chart_source E _
    have cf : ContinuousAt f x :=
      (((chartAt E p.1).symm.continuousAt t₁).comp
        (f := Prod.fst) (x := x) continuousAt_fst).mul
        (((chartAt E p.2).symm.continuousAt t₂).comp
          (f := Prod.snd) (x := x) continuousAt_snd)
    have hs : ContDiffAt ℂ ⊤ (fun z => ρ (f z)) x := by
      simp only [f,map_mul]
      exact ((writeCoord p.1 _ t₁).1.comp x contDiffAt_fst).mul
        ((writeCoord p.2 _ t₂).1.comp x contDiffAt_snd)
    rw [contMDiffAt_iff]
    exact ⟨continuous_mul.continuousAt,(readCoord _ f x hx cf hs).contDiffWithinAt⟩
  have hi : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ⊤ (fun a : H => a⁻¹) := by
    intro a
    let f := fun z : E => ((chartAt E a).symm z)⁻¹
    let x := chartAt E a a
    have ha := mem_chart_source E a
    have ht := (chartAt E a).map_source ha
    have hx : f x ∈ (chartAt E (a⁻¹)).source := by
      dsimp only [f,x]
      rw [(chartAt E a).left_inv ha]
      exact mem_chart_source E _
    have cf : ContinuousAt f x := ((chartAt E a).symm.continuousAt ht).inv
    rw [contMDiffAt_iff]
    exact ⟨continuous_inv.continuousAt,
      (readCoord _ f x hx cf (writeCoord a x ht).2).contDiffWithinAt⟩
  letI : LieGroup 𝓘(ℂ,E) ⊤ H := { contMDiff_mul := hm, contMDiff_inv := hi }
  letI : LieGroup 𝓘(ℂ,E) ∞ H := inferInstance
  refine ⟨inferInstance,inferInstance,?_⟩
  apply bracketInChart B P hp leib ρ C.u C.deriv center tr
    (fun g z => (target g z).trans (target 1 z).symm) _ _ coord
  · intro g hg
    have h : (1 : H)⁻¹ * g ∈ c.source := hg.2
    change c ((1 : H)⁻¹ * g) = P (ρ g - 1)
    rw [C.read _ h,inv_one,one_mul]
  · intro z hz
    change ρ (1 * c.symm z) = C.u z
    rw [one_mul]
    exact (C.write z ((target 1 z).mp hz)).2.2.1

end ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration
end
