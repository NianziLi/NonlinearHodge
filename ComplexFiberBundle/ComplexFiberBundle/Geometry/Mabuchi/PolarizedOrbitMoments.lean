import ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction
import ComplexFiberBundle.Geometry.Mabuchi.TotallyGeodesicOrbit
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open private action_flow from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedExponentialFixedPoint

variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {P : LieChart J E}

/-- A curve in the group, written in the Lie chart, gives the same
coordinate velocity in the inverse-patch convention used for polarized
holomorphic vector fields. -/
theorem patchVelocity (W : HolAction P n Y) {g : ℝ → J} {X : E} (hg : P.Curve g X)
    (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    HasDerivAt (fun t => reader p ((W.back (g t)).e (p.param x))) (W.field p X x) 0 := by
  have hf : HasFDerivAt (W.coord p) (fderiv ℝ (W.coord p) (0,x)) (P.e (g 0),x) := by
    rw [hg.start,P.centre]
    exact ((W.regular p x hx).1.differentiableAt (by simp)).hasFDerivAt
  have h := hf.comp_hasDerivAt 0 (hg.speed.prodMk (hasDerivAt_const (0 : ℝ) x))
  apply h.congr_of_eventuallyEq
  have ht : Tendsto (fun t => (W.back (g t)).e (p.param x)) (𝓝 0) (𝓝 (p.param x)) := by
    have hh := (W.joint.tendsto (g 0,p.param x)).comp
      (hg.cont.tendsto.prodMk_nhds (tendsto_const_nhds (x := p.param x)))
    rw [hg.start,W.one] at hh
    exact hh
  have hm : p.param x ∈ chartSet p := ⟨x,hx,rfl⟩
  filter_upwards [hg.inverse_chart,ht.eventually (p.openImage.mem_nhds hm)] with t hi hv
  change reader p ((W.back (g t)).e (p.param x)) =
    recover p ((W.back (P.e.symm (P.e (g t)))).e (p.param x))
  rw [hi]
  obtain ⟨u,hu,he⟩ := hv
  change p.param u = (W.back (g t)).e (p.param x) at he
  rw [← he,(recover_spec p u hu).1]
  exact (Classical.choose_spec (patchInverse p)).1 u hu

/-- The one-parameter subgroup of a stabilizer velocity has Hamiltonian
vector field. The action used to compute the velocity may be a subgroup
of the full polarized group. -/
theorem polarizedVelocity (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om) (W : HolAction P n Y)
    (hlift : ∀ g, ∃ B, HolLift L (W.back g) B)
    (D : P.Exponential) (X : P.lie (W.stabilizer om)) :
    ∃ Z : hamiltonians om, ∀ p : Patch n Y, ∀ x ∈ p.dom,
      patchField Z.val p x = W.field p X.val x := by
  obtain ⟨c,hd,hol,_,_⟩ := generalExponentialChart G.model G.carrier
  let g := fun t : ℝ => D.exp (t • X.val)
  have hg : P.Curve g X.val := D.tangent _
  have hm : ∀ t, g t ∈ W.stabilizer om := W.exp_fixed ho D (W.dF_lie ho X.property)
  let b := fun t => W.back (g t)
  have h₀ : ∀ y, (b 0).e y = y := by simp only [b,hg.start,W.one,implies_true]
  have hc (y : Y) : ContinuousAt (fun t => (b t).e y) 0 :=
    (W.joint.tendsto (g 0,y)).comp (hg.cont.tendsto.prodMk_nhds tendsto_const_nhds)
  have hs (t) : Stabilizes L om (b t) := ⟨hm t,hlift (g t)⟩
  obtain ⟨u,hu,he⟩ := recoverStabilizer A ho hL c hd hol (b := b) h₀
    (fun y => (hc y).continuousWithinAt) (fun t _ => hs t)
    (fun p => W.field p X.val)
    (fun p x hx => (patchVelocity W hg p x hx).hasDerivWithinAt)
  have hz : A.rho u ∈ hamiltonians om := by
    apply (polarizedKillingPotentials ho hL).2.1 _ |>.mpr
    obtain ⟨F,hφ,hF⟩ := action_flow A c hd hol u
    refine ⟨F,fun p x _ => by rw [hF],?_⟩
    intro t
    rw [hφ]
    exact ⟨hu t,A.lift _⟩
  exact ⟨⟨_,hz⟩,he⟩


/-- Conjugating the group curve corresponds to passing to the transported
patch. The subgroup acts by pullbacks, so `back` reverses products. -/
theorem fieldConjugation (W : HolAction P n Y) (a : J) (X : E)
    (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    W.field p (P.ad a X) x = W.field (move (W.back a) p) X x := by
  let g := fun t : ℝ => P.e.symm (t • X)
  have hg : P.Curve g X := P.line X
  let k := W.back a
  let d := move k p
  have hm : d.param x ∈ chartSet d := ⟨x,hx,rfl⟩
  have ht : Tendsto (fun t => (W.back (g t)).e (d.param x)) (𝓝 0) (𝓝 (d.param x)) := by
    have hh := (W.joint.tendsto (g 0,d.param x)).comp
      (hg.cont.tendsto.prodMk_nhds (tendsto_const_nhds (x := d.param x)))
    rw [hg.start,W.one] at hh
    exact hh
  apply (patchVelocity W (hg.conj a) p x hx).unique
  apply (patchVelocity W hg d x hx).congr_of_eventuallyEq
  filter_upwards [ht.eventually (d.openImage.mem_nhds hm)] with t hv
  rw [W.mul,W.mul]
  obtain ⟨u,hu,h⟩ := hv
  change d.param u = (W.back (g t)).e (d.param x) at h
  change reader p ((W.back a⁻¹).e ((W.back (g t)).e (d.param x))) = _
  rw [← h]
  change reader p ((W.back a⁻¹).e ((W.back a).e (p.param u))) = _
  rw [← W.mul,mul_inv_cancel,W.one]
  exact ((Classical.choose_spec (patchInverse p)).1 u hu).trans
    ((Classical.choose_spec (patchInverse d)).1 u hu).symm

/-- A linear map into actual Hamiltonian vector fields, with its
coordinate realization and equivariance for the stabilizer. -/
theorem orbitHamiltonians (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om) (W : HolAction P n Y)
    (hlift : ∀ g, ∃ B, HolLift L (W.back g) B) (D : P.Exponential) :
    ∃ Z : P.lie (W.stabilizer om) →ₗ[ℝ] hamiltonians om,
      (∀ X (p : Patch n Y), ∀ x ∈ p.dom, patchField (Z X).val p x = W.field p X.val x) ∧
      (∀ a (ha : a ∈ W.stabilizer om) X,
        Z (P.conjugateLie ha X) = inverseAdjoint (W.back a) ha (Z X)) := by
  choose f hf using polarizedVelocity A ho hL W hlift D
  let Z : P.lie (W.stabilizer om) →ₗ[ℝ] hamiltonians om := {
    toFun := f
    map_add' := by
      intro X U
      apply Subtype.ext
      apply patch_ext
      intro p x hx
      change patchField (f (X+U)).val p x = patchField ((f X).val + (f U).val) p x
      rw [patch_add,hf _ p x hx,hf _ p x hx,hf _ p x hx]
      unfold HolAction.field
      rw [show ((X+U).val,(0 : Coord n)) = (X.val,(0 : Coord n)) + (U.val,0)
        from Prod.ext rfl (add_zero _).symm,map_add]
    map_smul' := by
      intro r X
      apply Subtype.ext
      apply patch_ext
      intro p x hx
      change patchField (f (r • X)).val p x = patchField (r • (f X).val) p x
      rw [patch_smul,hf _ p x hx,hf _ p x hx]
      unfold HolAction.field
      rw [show ((r • X).val,(0 : Coord n)) = r • (X.val,(0 : Coord n))
        from Prod.ext rfl (smul_zero _).symm,map_smul] }
  refine ⟨Z,hf,?_⟩
  intro a ha X
  apply Subtype.ext
  apply patch_ext
  intro p x hx
  change patchField (f (P.conjugateLie ha X)).val p x =
    patchField (pullField (W.back a) (f X).val) p x
  rw [hf _ p x hx,pullField_patch _ _ _ _ hx,hf X (move (W.back a) p) x hx]
  exact fieldConjugation W a X.val p x hx


/-- The polarized primitives define a moment map for the orbit calculus.
Negation accounts for the sign convention of the latter. -/
theorem polarizedOrbitMoments (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om) (W : HolAction P n Y)
    (hlift : ∀ g, ∃ B, HolLift L (W.back g) B) (D : P.Exponential) :
    Nonempty (Orbit.MomentMap W om) := by
  obtain ⟨Z,hZ,had⟩ := orbitHamiltonians A ho hL W hlift D
  obtain ⟨μ,_,hn,he⟩ := (polarizedKillingPotentials ho hL).2.2.2
  let H : P.lie (W.stabilizer om) →ₗ[ℝ] (Y → ℝ) := {
    toFun := fun X y => -(μ y (Z X))
    map_add' := by
      intro X U
      ext y
      simp only [map_add,Pi.add_apply,neg_add]
    map_smul' := by
      intro r X
      ext y
      simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_neg] }
  refine ⟨⟨H,?_,?_,?_⟩⟩
  · intro X
    exact ⟨(hn (Z X)).1.1.neg,fun p => ((hn (Z X)).1.2 p).neg⟩
  · intro X p x hx v
    change fderiv ℝ (fun t => -(μ (p.param t) (Z X))) x v =
      - om p x (W.field p X.val x) v
    rw [fderiv_fun_neg,(hn (Z X)).2.1 p x hx,hZ X p x hx]
    rfl
  · intro a ha X
    funext y
    change -(μ y (Z (P.conjugateLie ha X))) = -(μ ((W.back a).e y) (Z X))
    rw [had a ha,(he (W.back a) ⟨ha,hlift a⟩).2.2 y (Z X)]


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
