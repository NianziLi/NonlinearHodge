import ComplexFiberBundle.Geometry.HodgeVariation.OrbitLevelChart
import ComplexFiberBundle.Geometry.HodgeVariation.FiberNoReflection

noncomputable section
open Set Filter Module
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X : Type*} {r : Plots X} {n : ℕ}

namespace OrbitChart

variable {Y : Type*} {s : Plots Y} {k m : ℕ} (O : OrbitChart r n)
    (p : (openParam O.U O.op).Pts)

theorem periodic_derivative (g : O.Γ) (hg : O.act g p = p) :
    let A := fderiv ℂ (O.actionMap g) p.val
    ∃ d : ℕ, 0 < d ∧ ∀ x, A^[d] x = x := by
  let _ := O.grp
  let _ := O.finite
  intro A
  have hf : O.actionMap g p.val = p.val := (O.actionMap_apply g p).trans
    (congrArg Subtype.val hg)
  have he (d : ℕ) (x : Coord n) :
      fderiv ℂ (O.actionMap (g^d)) p.val x = A^[d] x := by
    induction d generalizing x with
    | zero =>
      erw [pow_zero,(O.actionMap_one p).fderiv_eq (𝕜 := ℂ),(hasFDerivAt_id (𝕜 := ℂ) p.val).fderiv]
      rfl
    | succ d ih =>
      have hh : DifferentiableAt ℂ (O.actionMap (g^d)) (O.actionMap g p.val) := by
        erw [hf]
        exact (O.analytic_actionMap _ p).differentiableAt
      erw [pow_succ,(O.actionMap_mul p _ _).fderiv_eq (𝕜 := ℂ),
        fderiv_comp _ hh (O.analytic_actionMap g p).differentiableAt,
        hf]
      exact ih (A x)
  refine ⟨orderOf g,orderOf_pos g,fun x => ?_⟩
  erw [← he,pow_orderOf_eq_one,(O.actionMap_one p).fderiv_eq (𝕜 := ℂ),(hasFDerivAt_id (𝕜 := ℂ) p.val).fderiv]
  rfl

theorem fixed_derivative {P : Coord n → Coord m} (hp : AnalyticAt ℂ P p.val)
    (base : ∀ g, ∀ᶠ z in 𝓝 p.val, P (O.actionMap g z) = P z)
    (g : O.Γ) (hg : O.act g p = p) :
    ∀ x, fderiv ℂ P p.val (fderiv ℂ (O.actionMap g) p.val x) = fderiv ℂ P p.val x := by
  have he : P ∘ O.actionMap g =ᶠ[𝓝 p.val] P := base g
  have hv : O.actionMap g p.val = p.val := (O.actionMap_apply g p).trans
    (congrArg Subtype.val hg)
  have hd : DifferentiableAt ℂ P (O.actionMap g p.val) := hv.symm ▸ hp.differentiableAt
  have hh := he.fderiv_eq (𝕜 := ℂ)
  erw [fderiv_comp _ hd (O.analytic_actionMap _ p).differentiableAt,hv] at hh
  exact DFunLike.congr_fun hh

theorem intertwine (F : OrbitChart s k) (p' : (openParam F.U F.op).Pts)
    {u : Coord k → Coord n} (hu : u p'.val = p.val) (au : AnalyticAt ℂ u p'.val)
    {g : O.Γ} {h : F.Γ} (hh : F.act h p' = p')
    (he : ∀ᶠ z in 𝓝 p'.val, u (F.actionMap h z) = O.actionMap g (u z)) :
    ∀ x, fderiv ℂ u p'.val (fderiv ℂ (F.actionMap h) p'.val x) =
      fderiv ℂ (O.actionMap g) p.val (fderiv ℂ u p'.val x) := by
  have eq : u ∘ F.actionMap h =ᶠ[𝓝 p'.val] O.actionMap g ∘ u := he
  have h₁ : F.actionMap h p'.val = p'.val :=
    (F.actionMap_apply h p').trans (congrArg Subtype.val hh)
  have d₁ : DifferentiableAt ℂ u (F.actionMap h p'.val) := by
    erw [h₁]; exact au.differentiableAt
  have d₂ : DifferentiableAt ℂ (O.actionMap g) (u p'.val) := by
    erw [hu]; exact (O.analytic_actionMap _ p).differentiableAt
  have hd := eq.fderiv_eq (𝕜 := ℂ)
  erw [fderiv_comp _ d₁ (F.analytic_actionMap _ p').differentiableAt,
    fderiv_comp _ d₂ au.differentiableAt,h₁,hu] at hd
  exact DFunLike.congr_fun hd

theorem local_inj_of_identity (fix : ∀ g, O.act g p = p)
    (hid : ∀ g, fderiv ℂ (O.actionMap g) p.val = ContinuousLinearMap.id ℂ (Coord n)) :
    ∃ W ∈ 𝓝 p, InjOn O.w W := by
  let _ := O.grp
  let _ := O.finite
  have hf (g) : O.actionMap g =ᶠ[𝓝 p.val] id :=
    finite_flat O.actionMap (fun h => O.analytic_actionMap h p) (O.actionMap_one p)
      (O.actionMap_mul p) ((O.actionMap_apply g p).trans (congrArg Subtype.val (fix g))) (hid g)
  have ha : ∀ᶠ x in 𝓝 p, ∀ g, O.act g x = x := by
    apply eventually_all.mpr
    intro g
    filter_upwards [(continuous_subtype_val.continuousAt (x := p)).eventually (hf g)] with x hx
    exact Subtype.ext ((O.actionMap_apply g x).symm.trans hx)
  refine ⟨_,ha,?_⟩
  intro y hy z _ he
  obtain ⟨g,rfl⟩ := (O.orbits y z).mp he
  exact (hy g).symm

end OrbitChart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
