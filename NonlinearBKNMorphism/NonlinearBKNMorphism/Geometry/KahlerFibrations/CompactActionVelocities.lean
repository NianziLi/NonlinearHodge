import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedKillingPotentials
import NonlinearBKNMorphism.Algebra.LieTheory.OneParameterExtension
import Mathlib
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


universe u v

/-- Real version of the finite selection argument for tangent fields.
It applies to an arbitrary separating family of scalar observations. -/
private theorem chooseTests {I : Type v} (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M],
      Module.finrank ℝ M ≤ d → ∀ L : I → Module.Dual ℝ M,
      (∀ w : M, (∀ i, L i w = 0) → w = 0) →
      ∃ (m : ℕ) (t : Fin m → I),
        Function.Bijective (fun w : M => fun k => L (t k) w) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro M am mm fm hd L sep
    by_cases hz : ∀ w : M, w = 0
    · refine ⟨0, (fun i => Fin.elim0 i), ?_, ?_⟩
      · intro a b _
        exact (hz a).trans (hz b).symm
      · intro q
        exact ⟨0, funext fun i => Fin.elim0 i⟩
    obtain ⟨v, hv⟩ := not_forall.mp hz
    have hn : ¬ ∀ i, L i v = 0 := fun h => hv (sep v h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    let W := LinearMap.ker (L i)
    have hproper : W ≠ ⊤ := by
      intro he
      have hm : v ∈ W := by simp [he]
      exact hi (LinearMap.mem_ker.mp hm)
    have hlt : Module.finrank ℝ W < d := by
      refine lt_of_lt_of_le ?_ hd
      refine lt_of_le_of_ne (Submodule.finrank_le W) ?_
      intro heq
      apply hproper
      apply Submodule.eq_top_of_finrank_eq
      exact heq
    let K : I → Module.Dual ℝ W := fun j => (L j).comp W.subtype
    have sk : ∀ w : W, (∀ j, K j w = 0) → w = 0 := by
      intro w hw
      exact Subtype.ext (sep w.val hw)
    obtain ⟨m, t, hinj, hsur⟩ := ih (Module.finrank ℝ W) hlt W le_rfl K sk
    let q : Fin (m + 1) → I := Fin.cons i t
    have q0 : q 0 = i := by simp [q]
    have qs (k : Fin m) : q k.succ = t k := by simp [q]
    refine ⟨m + 1, q, ?_, ?_⟩
    · intro a b hab
      have h0 : L (q 0) a = L (q 0) b := congrFun hab 0
      rw [q0] at h0
      let w : W := ⟨a - b, by
        change L i (a - b) = 0
        rw [map_sub, h0, sub_self]⟩
      have hw : w = 0 := by
        apply hinj
        funext k
        have hk : L (q k.succ) a = L (q k.succ) b := congrFun hab k.succ
        rw [qs] at hk
        change L (t k) (a - b) = L (t k) 0
        rw [map_sub, hk, sub_self, map_zero]
      exact sub_eq_zero.mp (show a - b = 0 from congrArg (fun x : W => x.val) hw)
    · intro y
      let a : M := (y 0 / L i v) • v
      have ha : L i a = y 0 := by
        unfold a
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi]
      obtain ⟨w, hw⟩ := hsur (fun k => y k.succ - L (t k) a)
      refine ⟨w.val + a, ?_⟩
      funext k
      change L (q k) (w.val + a) = y k
      cases k using Fin.cases with
      | zero =>
        have hw0 : L i w.val = 0 := w.property
        rw [q0, map_add, hw0, zero_add, ha]
      | succ j =>
        have hj : L (t j) w.val = y j.succ - L (t j) a := congrFun hw j
        rw [qs, map_add, hj, sub_add_cancel]


variable {K E A : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ K]

/-- If a family of smooth observations separates tangent vectors at a
point, a continuous curve arriving there and differentiable in every
observation has a right derivative. This includes the case K = 0. -/
theorem derivative_of_samples (P : A → K → E) (hc : ∀ a, ContDiffAt ℝ ∞ (P a) 0)
    (hs : ∀ v, (∀ a, fderiv ℝ (P a) 0 v = 0) → v = 0)
    {x : ℝ → K} (hzero : x 0 = 0) (hx : Tendsto x (𝓝[Icc 0 1] 0) (𝓝 0))
    (hd : ∀ a, DifferentiableWithinAt ℝ (P a ∘ x) (Icc 0 1) 0) :
    DifferentiableWithinAt ℝ x (Icc 0 1) 0 := by
  let : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let B := A × (E →L[ℝ] ℝ)
  let F : B → K → ℝ := fun i => i.2 ∘ P i.1
  let L : B → Module.Dual ℝ K := fun i => (i.2.comp (fderiv ℝ (P i.1) 0)).toLinearMap
  have sep : ∀ v : K, (∀ i, L i v = 0) → v = 0 := by
    intro v hv
    apply hs v
    intro a
    obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℝ (fderiv ℝ (P a) 0 v)
    exact norm_eq_zero.mp (hf.symm.trans (hv (a,f)))
  obtain ⟨m,t,hb⟩ := chooseTests (Module.finrank ℝ K) K le_rfl L sep
  let e : K ≃L[ℝ] (Fin m → ℝ) :=
    (LinearEquiv.ofBijective (LinearMap.pi (fun j => L (t j))) hb).toContinuousLinearEquiv
  let f := fun y : K => fun j => F (t j) y
  have c : ContDiffAt ℝ ∞ f 0 := contDiffAt_pi.mpr fun j =>
    (t j).2.contDiff.contDiffAt.comp _ (hc (t j).1)
  have d : HasFDerivAt f e.toContinuousLinearMap 0 := by
    have hd' : ∀ j, HasFDerivAt (F (t j))
        ((t j).2.comp (fderiv ℝ (P (t j).1) 0)) 0 :=
      fun j => (t j).2.hasFDerivAt.comp 0 (((hc (t j).1).differentiableAt (by simp)).hasFDerivAt)
    exact hasFDerivAt_pi.mpr hd'
  have h := c.hasStrictFDerivAt d (by simp)
  have near := h.eventually_left_inverse
  have dx : DifferentiableWithinAt ℝ (f ∘ x) (Icc 0 1) 0 :=
    differentiableWithinAt_pi.mpr fun j =>
      (t j).2.differentiableAt.comp_differentiableWithinAt _ (hd (t j).1)
  have eq : x 0 = 0 := hzero
  have dg : DifferentiableAt ℝ (h.localInverse f e 0) ((f ∘ x) 0) := by
    rw [Function.comp_apply,eq]
    exact h.to_localInverse.hasFDerivAt.differentiableAt
  apply (dg.comp_differentiableWithinAt _ dx).congr_of_eventuallyEq
  · filter_upwards [hx.eventually near] with u hu
    exact hu.symm
  · rw [Function.comp_apply,Function.comp_apply,eq,h.localInverse_apply_image]

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]


local notation "I₀" => Icc (0:ℝ) 1

/-- A faithful compact Lie group action with image the polarized
stabilizer, and its derivative in an identity chart. Smoothness
and the formula for the differential are only needed at the identity. -/
structure CompactAction (L : LineAtlas n Y ι) (om : Forms n Y) (C : Frame J K)
    (rhoK : K →ₗ[ℝ] holFields (Coord n) Y) where
  act : J → Bihol n Y
  one : ∀ y, (act 1).e y = y
  mul : ∀ j k y, (act (j*k)).e y = (act j).e ((act k).e y)
  cont : Continuous (fun p : J × Y => (act p.1).e p.2)
  faithful : Function.Injective (fun j => fun y => (act j).e y)
  immersion : Function.Injective rhoK
  image : ∀ f : Bihol n Y, Stabilizes L om f ↔ ∃ j, ∀ y, (act j).e y = f.e y
  regular : ∀ c d : Patch n Y, ∀ x ∈ c.dom, c.param x ∈ chartSet d →
    ContDiffAt ℝ ∞ (fun p : K × (Coord n) => reader d ((act (C.pt p.1)).e (c.param p.2))) (0,x)
  tangent : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
    fderiv ℝ (fun z => reader c ((act (C.pt z)).e (c.param x))) 0 v = patchField (rhoK v) c x

variable {C : Frame J K} {rhoK : K →ₗ[ℝ] holFields (Coord n) Y} (A : CompactAction L om C rhoK)

namespace CompactAction

private def observe (c : Patch n Y) (x : (Coord n)) (z : K) := reader c ((A.act (C.pt z)).e (c.param x))

private lemma smooth_observe (c : Patch n Y) (x : (Coord n)) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (A.observe c x) 0 :=
  (A.regular c c x hx ⟨x,hx,rfl⟩).comp (f := fun z => (z,x)) (0:K)
    (contDiffAt_id.prodMk contDiffAt_const)

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    [FiniteDimensional ℝ K]

section Evaluation

variable [CompactSpace J]

omit [CompactSpace Y] in
include A in
/-- Differentiability of all point evaluations is enough to recover
the velocity in the Lie group. Compactness first gives continuity
of the lift by faithfulness of the action. -/
theorem recover {b : ℝ → Bihol n Y} (b0 : ∀ y, (b 0).e y = y)
    (bc : ∀ y, ContinuousWithinAt (fun t => (b t).e y) I₀ 0)
    (bs : ∀ t ∈ I₀, Stabilizes L om (b t)) (V : Patch n Y → (Coord n) → (Coord n))
    (bv : ∀ c : Patch n Y, ∀ x ∈ c.dom, HasDerivWithinAt
      (fun t => reader c ((b t).e (c.param x))) (V c x) I₀ 0) :
    ∃ u : K, ∀ c : Patch n Y, ∀ x ∈ c.dom, patchField (rhoK u) c x = V c x := by
  classical
  let j (t : ℝ) := if h : t ∈ I₀ then ((A.image _).mp (bs t h)).choose else 1
  have ev (t) (h : t ∈ I₀) (y) : (A.act (j t)).e y = (b t).e y := by
    unfold j
    rw [dite_eq_left h]
    exact ((A.image _).mp (bs t h)).choose_spec y
  have h0 : (0:ℝ) ∈ I₀ := ⟨le_rfl,zero_le_one⟩
  have jo : j 0 = 1 :=
    A.faithful (funext fun y => (ev 0 h0 y).trans ((b0 y).trans (A.one y).symm))
  let obs : J → Y → Y := fun k y => (A.act k).e y
  have hcont : Continuous obs := continuous_pi fun y =>
    A.cont.comp (continuous_id.prodMk continuous_const)
  have he := hcont.isClosedEmbedding A.faithful
  have jt : Tendsto j (𝓝[I₀] 0) (𝓝 1) := by
    apply he.isEmbedding.isInducing.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro y
    have ht : Tendsto (fun t => (b t).e y) (𝓝[I₀] 0) (𝓝 (obs 1 y)) := by
      rw [show obs 1 y = (b 0).e y from (A.one y).trans (b0 y).symm]
      exact bc y
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun t h => (ev t h y).symm)
  let z := C.read ∘ j
  have z0 : z 0 = 0 := by simp only [z,Function.comp_apply,jo,C.read_one]
  have zt : Tendsto z (𝓝[I₀] 0) (𝓝 0) := C.read_lim.comp jt
  have hv (c : Patch n Y) (x : (Coord n)) (hx : x ∈ c.dom) :
      HasDerivWithinAt (A.observe c x ∘ z) (V c x) I₀ 0 := by
    refine (bv c x hx).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin,jt.eventually C.pt_read] with t ht hj
      change reader c ((A.act (C.pt (C.read (j t)))).e (c.param x)) = _
      rw [hj,ev t ht]
    · rw [Function.comp_apply,z0,observe,C.pt_zero,← jo,ev _ h0]
  let P : (Σ c : Patch n Y, c.dom) → K → (Coord n) := fun q => A.observe q.1 q.2.val
  have sep (u) (h : ∀ q, fderiv ℝ (P q) 0 u = 0) : u = 0 := by
    apply A.immersion
    rw [map_zero]
    apply patch_ext
    intro c x hx
    rw [← A.tangent c x hx u]
    refine (h ⟨c,x,hx⟩).trans ?_
    unfold patchField
    exact (map_zero _).symm
  have dz := derivative_of_samples P (fun q => A.smooth_observe q.1 q.2.val q.2.property)
    sep z0 zt (fun q => (hv q.1 q.2.val q.2.property).differentiableWithinAt)
  refine ⟨derivWithin z I₀ 0,?_⟩
  intro c x hx
  have hg : HasFDerivAt (A.observe c x) (fderiv ℝ (A.observe c x) 0) (z 0) := by
    rw [z0]
    exact ((A.smooth_observe c x hx).differentiableAt (by simp)).hasFDerivAt
  rw [← A.tangent c x hx]
  exact (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _
    (hg.comp_hasDerivWithinAt 0 dz.hasDerivWithinAt) (hv c x hx)

end Evaluation
end CompactAction

namespace CompactAction
variable [IsTopologicalGroup J] [FiniteDimensional ℝ K]
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

include A in
/-- Integrating a tangent vector of the compact group and acting on Y
produces the actual polarised flow of the infinitesimal field. -/
theorem generated (v : K) : Infinitesimal L om (rhoK v) := by
  obtain ⟨γ,hγ,hg⟩ := C.lineExists v
  have hc : Continuous γ := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s : ℝ => s-t)
    have ht' : Tendsto (fun s => γ (s-t) * γ t) (𝓝 t) (𝓝 (γ t)) := by
      simpa using (hγ.tend.comp ht).mul_const (γ t)
    exact ht'.congr' (Eventually.of_forall fun s => by rw [← hγ.add,sub_add_cancel])
  have shift (t : ℝ) : ∀ᶠ s in 𝓝 t, γ s = C.pt (C.read (γ (s-t))) * γ t := by
    have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s : ℝ => s-t)
    filter_upwards [(hγ.tend.comp ht).eventually C.pt_read] with s hs
    rw [show C.pt (C.read (γ (s-t))) = γ (s-t) from hs,← hγ.add,sub_add_cancel]
  obtain ⟨F,hF⟩ := compactHolomorphicFlow (rhoK v)
  have hz (y) : (A.act (γ 0)).e y = y := by rw [hγ.zero,A.one]
  have ha (t s y) : (A.act (γ (t+s))).e y = (A.act (γ t)).e ((A.act (γ s)).e y) := by
    rw [hγ.add,A.mul]
  have hj : Continuous (fun p : ℝ × Y => (A.act (γ p.1)).e p.2) :=
    A.cont.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  have hm (c d : Patch n Y) (t : ℝ) (x : (Coord n)) (hx : x ∈ c.dom)
      (hy : (A.act (γ t)).e (c.param x) ∈ chartSet d) :
      ContDiffAt ℝ ∞ (fun p : ℝ × (Coord n) => reader d ((A.act (γ p.1)).e (c.param p.2))) (t,x) := by
    let c' := move (A.act (γ t)) c
    let f := fun p : ℝ × (Coord n) => (C.read (γ (p.1-t)),p.2)
    have h₁ : ContDiffAt ℝ ∞ (fun s => C.read (γ s)) (((t,x) : ℝ × (Coord n)).1-t) := by
      simp only [sub_self]
      exact hg
    have h₂ : ContDiffAt ℝ ∞ f (t,x) :=
      (h₁.comp (f := fun p : ℝ × Coord n => p.1-t) (t,x) (contDiffAt_fst.sub contDiffAt_const)).prodMk contDiffAt_snd
    have h₃ : ContDiffAt ℝ ∞ (fun p : K × (Coord n) =>
        reader d ((A.act (C.pt p.1)).e (c'.param p.2))) (f (t,x)) := by
      simp only [f,sub_self,hγ.zero,C.read_one]
      exact A.regular c' d x hx hy
    apply (h₃.comp (t,x) h₂).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (t,x)).eventually (shift t)] with p hp
    change reader d ((A.act (γ p.1)).e (c.param p.2)) =
      reader d ((A.act (C.pt (C.read (γ (p.1-t))))).e ((A.act (γ t)).e (c.param p.2)))
    rw [hp,A.mul]
  have hv (d : Patch n Y) (t : ℝ) (y : Y) (hy : (A.act (γ t)).e y ∈ chartSet d) :
      HasDerivAt (fun s => reader d ((A.act (γ s)).e y))
        (patchField (rhoK v) d (reader d ((A.act (γ t)).e y))) t := by
    let x := reader d ((A.act (γ t)).e y)
    have hx : x ∈ d.dom := (readSpec d hy).1
    have hh : HasFDerivAt (A.observe d x) (fderiv ℝ (A.observe d x) 0) (C.read (γ 0)) := by
      rw [hγ.zero,C.read_one]
      exact ((A.smooth_observe d x hx).differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun s => A.observe d x (C.read (γ s))) (patchField (rhoK v) d x)
        (t-t) := by
      rw [sub_self,← A.tangent d x hx]
      exact hh.comp_hasDerivAt 0 hγ.deriv
    apply (hd.comp_sub_const t t).congr_of_eventuallyEq
    filter_upwards [shift t] with s hs
    rw [hs,A.mul]
    unfold observe
    rw [show d.param x = (A.act (γ t)).e y from (readSpec d hy).2.1]
  have hol : ∀ c, ContDiffOn ℂ ∞ (patchField (rhoK v) c) c.dom := hF ▸ F.hol
  exact ⟨⟨fun t => A.act (γ t),patchField (rhoK v),hol,hz,ha,hj,hm,hv⟩,
    fun _ _ _ => rfl,fun t => (A.image _).mpr ⟨γ t,fun _ => rfl⟩⟩

variable [CompactSpace J]
include A in
theorem range_iff (Z : holFields (Coord n) Y) :
    Z ∈ LinearMap.range rhoK ↔ Infinitesimal L om Z := by
  constructor
  · rintro ⟨v,rfl⟩
    exact A.generated v
  · rintro ⟨F,hF,hk⟩
    obtain ⟨v,hv⟩ := A.recover (b := F.φ) F.zero
      (fun y => (F.continuous_curve y).continuousAt.continuousWithinAt)
      (fun t _ => hk t) F.W (fun c _ hx => (motion_derivative F c hx).hasDerivWithinAt)
    exact ⟨v,patch_ext fun c x hx => (hv c x hx).trans (hF c x hx)⟩

end CompactAction

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end
