import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseReductivity
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGeodesicOrbit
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

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {P : LieChart J E}


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
  {a : AlbaneseMap n Y V T}
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives



/-- The normalized primitive intertwines every isometry, independently of
a line bundle. The vector fields are the actual Hamiltonian ones. -/
theorem equivariant_primitive (ho : Kahler om) :
    ∃ μ : Y → Module.Dual ℝ (hamiltonians om), NormalizedMoment om μ ∧
      ∀ k : Bihol n Y, ∀ hk : pull k om = om, ∀ y : Y, ∀ Z : hamiltonians om,
        μ (k.e y) Z = μ y (inverseAdjoint k hk Z) := by
  obtain ⟨⟨N,hN,_⟩,hnat⟩ := normalizedPrimitiveNaturality om ho
  let P := N.comp (ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling.exactContraction om)
  let μ (y : Y) : Module.Dual ℝ (hamiltonians om) :=
    (LinearMap.proj y).comp ((smoothFunctions n Y).subtype.comp P)
  have hμ (Z : hamiltonians om) : SmoothPotential (n := n) (fun y => μ y Z) := (P Z).property

  refine ⟨μ,?_,?_⟩
  · intro Z
    have h := hN (ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling.exactContraction om Z)
    exact ⟨hμ Z,fun c x hx => congrFun (congrFun h.1 c) ⟨x,hx⟩,h.2⟩
  · intro k hk y Z
    change (N (ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling.exactContraction om Z)).val (k.e y) =
      (N (ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling.exactContraction om (inverseAdjoint k hk Z))).val y
    rw [inverseAdjoint_pull,hnat N hN k hk]
    rfl

/-- Recover the velocity of a compact direction inside the Albanese
kernel by sampling its action. -/
theorem albaneseVelocity (A : Action n Y (complexFrame G))
    (ho : Kahler om) (hA : PresentsKernel a A) (W : HolAction P n Y)
    (hlift : ∀ g, ∃ b, A.act b = W.back g)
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

  have hs (t) : pull (b t) om = om ∧ ∃ g, A.act g = b t := ⟨hm t,hlift (g t)⟩
  obtain ⟨u,hu,he⟩ := recoverStabilizer A ho c hd hol (b := b) h₀
    (fun y => (hc y).continuousWithinAt) (fun t _ => hs t)
    (fun p => W.field p X.val)
    (fun p x hx => (patchVelocity W hg p x hx).hasDerivWithinAt)
  have hz : A.rho u ∈ hamiltonians om := by

    rw [mem_hamiltonians]
    obtain ⟨F,hφ,hF⟩ := action_flow A c hd hol u
    exact hamiltonianOfGenerator ho F (fun p x _ => by rw [hF])
      (fun t => by rw [hφ]; exact hu t)
      (by rw [hF]; exact albanese_tangent A hA c hd hol u)
  exact ⟨⟨_,hz⟩,he⟩

theorem albaneseHamiltonians (A : Action n Y (complexFrame G))
    (ho : Kahler om) (hA : PresentsKernel a A) (W : HolAction P n Y)
    (hlift : ∀ g, ∃ b, A.act b = W.back g) (D : P.Exponential) :
    ∃ Z : P.lie (W.stabilizer om) →ₗ[ℝ] hamiltonians om,
      (∀ X (p : Patch n Y), ∀ x ∈ p.dom, patchField (Z X).val p x = W.field p X.val x) ∧
      (∀ a (ha : a ∈ W.stabilizer om) X,
        Z (P.conjugateLie ha X) = inverseAdjoint (W.back a) ha (Z X)) := by
  choose f hf using albaneseVelocity A ho hA W hlift D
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


/-- The sign is chosen to match the inverse-action convention. -/
theorem albaneseOrbitMoments (A : Action n Y (complexFrame G))
    (ho : Kahler om) (hA : PresentsKernel a A) (W : HolAction P n Y)
    (hlift : ∀ g, ∃ b, A.act b = W.back g) (D : P.Exponential) :
    Nonempty (Orbit.MomentMap W om) := by
  obtain ⟨Z,hZ,had⟩ := albaneseHamiltonians A ho hA W hlift D
  obtain ⟨μ,hn,he⟩ := equivariant_primitive ho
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
    rw [had a ha,he (W.back a) ha y (Z X)]


end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
