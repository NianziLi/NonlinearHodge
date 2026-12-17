import ComplexFiberBundle.Geometry.HodgeVariation.OrbitLevelDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicLevelChart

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

variable {Y : Type*} {s : Plots Y} {m : ℕ} (O : OrbitChart r n)
    (p : (openParam O.U O.op).Pts)

/-- If a point in the fixed fiber already admits a smooth coarse chart,
the centered joint quotient is locally injective at its representative.
Only the differential of the projection upstairs is assumed surjective. -/
theorem smooth_level (hr : ParamStable r)
    (i : Y → X) (hi : Function.Injective i)
    (hs : ∀ (Q : Parameter) (f : Q.Pts → Y), s Q f ↔ r Q (i ∘ f))
    (hst : ParamStable s) (fix : ∀ g, O.act g p = p)
    {P : Coord n → Coord m} (hP : AnalyticAt ℂ P p.val)
    (hp : ∀ᶠ x in 𝓝 p, O.w x ∈ range i ↔ P x.val = P p.val)
    (base : ∀ g, ∀ᶠ z in 𝓝 p.val, P (O.actionMap g z) = P z)
    (hsub : Function.Surjective (fderiv ℂ P p.val))
    (hA : ∀ g, NoReflection (fderiv ℂ (O.actionMap g) p.val))
    {y : Y} (hy : i y = O.w p) (good : ∃ C : GeometricChart s, y ∈ range C.c) :
    ∃ W ∈ 𝓝 p, InjOn O.w W := by
  obtain ⟨k,u,v,hu,hv,au,av,ru,rv,hT,ht⟩ := level_chart hP hsub
  obtain ⟨F,p',e,h₀,hx,hg⟩ := O.cut_level p hr i hi hs fix hp hu hv au av ru rv
  obtain ⟨C,x,hc⟩ := good
  have hC : F.w p' = C.c x := hi (by rw [hx,hc,hy])
  have hh (g) : ∀ x, fderiv ℂ u 0 (fderiv ℂ (F.actionMap (e g)) p'.val x) =
      fderiv ℂ (O.actionMap g) p.val (fderiv ℂ u 0 x) := by
    have h := O.intertwine p F p' (g := g) (u := u) (by rwa [h₀]) (by rwa [h₀])
      (hg g).1 (by rw [h₀]; exact (hg g).2)
    rw [h₀] at h ⊢
    exact h
  have ha (g) := O.fixed_derivative p hP base g (fix g)
  have hf (g) := O.periodic_derivative p g (fix g)
  have hB : ∀ h, F.act h p' = p' → NoReflection (fderiv ℂ (F.actionMap h) p'.val) := by
    intro h _
    obtain ⟨g,rfl⟩ := e.surjective h
    exact (hA g).restrict_kernel hT ht (ha g) (hh g) (hf g)
  apply O.local_inj_of_identity p fix
  intro g
  have hd := (F.stabilizer_germ C hst p' x hC hB (e g) (hg g).1).fderiv_eq (𝕜 := ℂ)
  erw [(hasFDerivAt_id (𝕜 := ℂ) p'.val).fderiv] at hd
  exact id_of_kernel_id ht (ha g) (hh g) (hf g) hd

end OrbitChart

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
