import NonlinearBKNMorphism.Geometry.KahlerFibrations.CompactActionVelocities
import NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections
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


/-- A path of polarized automorphisms based at the identity. Its
derivative on Y in the time direction is the specified field Z. -/
structure Orbit (L : LineAtlas n Y ι) (g : ℝ → Bihol n Y)
    (Z : holFields (Coord n) Y) : Prop where
  zero : ∀ y, (g 0).e y = y
  lift : ∀ t ∈ I₀, ∃ B, HolLift L (g t) B
  continuous : ∀ y, ContinuousAt (fun p : ℝ × Y => (g p.1).e p.2) (0,y)
  diff : ∀ c : Patch n Y, ∀ x ∈ c.dom, DifferentiableAt ℝ
    (fun p : ℝ × Coord n => reader c ((g p.1).e (c.param p.2))) (0,x)
  tangent : ∀ c : Patch n Y, ∀ x ∈ c.dom, fderiv ℝ
    (fun p : ℝ × Coord n => reader c ((g p.1).e (c.param p.2))) (0,x) (1,0) =
      patchField Z c x

/-- For the splitting, the full time-dependent solution of the
transport equation is used only through its initial right derivative. -/
def Transport (L : LineAtlas n Y ι) (om : Forms n Y) (g : ℝ → Bihol n Y) : Prop :=
  ∃ (a : ℝ → Bihol n Y) (W : holFields (Coord n) Y),
    (∀ y, (a 0).e y = y) ∧ (∀ y, ContinuousWithinAt (fun t => (a t).e y) I₀ 0) ∧
    (∀ t ∈ I₀, pull (a t) (pull (g t) om) = pull (g 0) om ∧ ∃ B, HolLift L (a t) B) ∧
    Infinitesimal L (pull (g 0) om) W ∧
    ∀ c : Patch n Y, ∀ x ∈ c.dom,
      HasDerivWithinAt (fun t => reader c ((a t).e (c.param x)))
        (Complex.I • patchField W c x) I₀ 0


def composition (g a : Bihol n Y) : Bihol n Y where
  e := a.e.trans g.e
  hol y := (g.hol _).comp y (a.hol y)
  invHol y := (a.invHol _).comp y (g.invHol y)

omit [BorelSpace Y] in
private theorem tau_id {i : ι} {y : Y} (h : y ∈ L.U i) : L.τ i i y = 1 := by
  apply mul_left_cancel₀ (L.nonzero i i y h h)
  rw [L.cocycle i i i y h h h,mul_one]

/-- Composition of holomorphic lifts. In an overlap one can use
any intermediate frame. Its transition cancels in the product. -/
theorem compose_lifts {g a : Bihol n Y}
    {G B : ι → ι → Y → ℂ} (hg : HolLift L g G) (hb : HolLift L a B) :
    ∃ S, HolLift L (composition g a) S := by
  choose m hm using fun y => L.cover (a.e y)
  let S := fun i j y => G (m y) j (a.e y) * B i (m y) y
  have change (i j i' j' r s : ι) (y : Y) (hi : y ∈ L.U i) (hj : g.e (a.e y) ∈ L.U j)
      (hi' : y ∈ L.U i') (hj' : g.e (a.e y) ∈ L.U j')
      (hr : a.e y ∈ L.U r) (hs : a.e y ∈ L.U s) :
      G s j' (a.e y) * B i' s y * L.τ i i' y =
        L.τ j j' (g.e (a.e y)) * (G r j (a.e y) * B i r y) := by
    rw [mul_assoc,hb.2.2 i r i' s y hi hr hi' hs,← mul_assoc,
      hg.2.2 r j s j' (a.e y) hr hj hs hj',mul_assoc]
  refine ⟨S,fun i j y hi hj => mul_ne_zero (hg.1 _ j _ (hm y) hj) (hb.1 i _ y hi (hm y)),
    ?_,fun i j i' j' y hi hj hi' hj' => change i j i' j' _ _ y hi hj hi' hj' (hm y) (hm y)⟩
  intro i j c x hx hi hj
  let r := m (c.param x)
  have hr : a.e (c.param x) ∈ L.U r := hm _
  have ht := (hg.2.1 r j (move a c) x hx hr hj).mul (hb.2.1 i r c x hx hi hr)
  apply ht.congr_of_eventuallyEq
  filter_upwards [(c.hol _ hx).continuousAt.eventually ((L.isOpen i).eventually_mem hi),
    ((move (composition g a) c).hol _ hx).continuousAt.eventually
      ((L.isOpen j).eventually_mem hj),
    ((move a c).hol _ hx).continuousAt.eventually ((L.isOpen r).eventually_mem hr)]
      with z hi' hj' hr'
  simpa only [tau_id hi',tau_id (show g.e (a.e (c.param z)) ∈ L.U j from hj'),mul_one,one_mul]
    using! change i j i j r (m (c.param z)) (c.param z) hi' hj' hi' hj' hr' (hm _)

private theorem pull_identity {g : Bihol n Y} (hz : ∀ y, g.e y = y) :
    pull g om = om := by
  funext c
  have he : move g c = c := by
    cases c
    simp only [move]
    congr 1
    exact funext fun x => hz _
  exact congrArg om he

private theorem pull_composition (g a : Bihol n Y) :
    pull (composition g a) om = pull a (pull g om) := by
  funext c
  rfl

variable {g : ℝ → Bihol n Y} {Z : holFields (Coord n) Y}

omit [BorelSpace Y] in
/-- Spatial derivative at the identity of the orbit of a point. -/
private theorem orbit_space (hg : Orbit L g Z) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) (w : Coord n) :
    fderiv ℝ (fun p : ℝ × Coord n => reader c ((g p.1).e (c.param p.2))) (0,x) (0,w) = w := by
  let i := ContinuousLinearMap.inr ℝ ℝ (Coord n)
  have h := (hg.diff c x hx).hasFDerivAt.comp (f := i) x i.hasFDerivAt
  have he : (fun p : ℝ × Coord n => reader c ((g p.1).e (c.param p.2))) ∘ i =ᶠ[𝓝 x] id := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    change reader c ((g 0).e (c.param z)) = z
    rw [hg.zero,read_param_c c hz]
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)) w

omit [BorelSpace Y] in
private theorem orbit_velocity (hg : Orbit L g Z) {a : ℝ → Bihol n Y}
    (ha : ∀ y, (a 0).e y = y) (hc : ∀ y, ContinuousWithinAt (fun t => (a t).e y) I₀ 0)
    {W : holFields (Coord n) Y}
    (hv : ∀ c : Patch n Y, ∀ x ∈ c.dom,
      HasDerivWithinAt (fun t => reader c ((a t).e (c.param x)))
        (Complex.I • patchField W c x) I₀ 0)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    HasDerivWithinAt (fun t => reader c ((composition (g t) (a t)).e (c.param x)))
      (patchField Z c x + Complex.I • patchField W c x) I₀ 0 := by
  let f := fun t => reader c ((a t).e (c.param x))
  let P := fun p : ℝ × Coord n => reader c ((g p.1).e (c.param p.2))
  have hmem : (a 0).e (c.param x) ∈ chartSet c := by
    rw [ha]
    exact ⟨x,hx,rfl⟩
  have he : f 0 = x := by unfold f; rw [ha,read_param_c c hx]
  have hd : HasDerivWithinAt f (Complex.I • patchField W c x) I₀ 0 := hv c x hx
  have dp : HasFDerivAt P (fderiv ℝ P (0,x)) (0,f 0) := by
    rw [he]
    exact (hg.diff c x hx).hasFDerivAt
  have dt : HasDerivWithinAt (fun t => (t,f t)) (1,Complex.I • patchField W c x) I₀ 0 :=
    (hasDerivWithinAt_id _ _).prodMk hd
  have dv : fderiv ℝ P (0,x) (1,Complex.I • patchField W c x) = patchField Z c x + Complex.I • patchField W c x := by
    rw [show ((1,Complex.I • patchField W c x) : ℝ × Coord n) = (1,0) + (0,Complex.I • patchField W c x) by simp,map_add]
    exact congrArg₂ (· + ·) (hg.tangent c x hx) (orbit_space hg c hx _)
  rw [← dv]
  refine (dp.comp_hasDerivWithinAt 0 dt).congr_of_eventuallyEq ?_ ?_
  · have near := hc (c.param x) (c.openImage.mem_nhds hmem)
    filter_upwards [near] with t ht
    change reader c ((g t).e ((a t).e (c.param x))) =
      reader c ((g t).e (c.param (reader c ((a t).e (c.param x)))))
    rw [(readSpec c ht).2.1]
  · change reader c ((g 0).e ((a 0).e (c.param x))) = reader c ((g 0).e (c.param (f 0)))
    rw [he,ha]

variable {C : Frame J K} {rhoK : K →ₗ[ℝ] holFields (Coord n) Y}
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] [CompactSpace J]
    [FiniteDimensional ℝ K] [IsTopologicalGroup J]

/-- Apply the compact action criterion to the curve g(t) a(t).
Only the right derivative of a at zero is required. -/
theorem velocity_decomposition (A : CompactAction L om C rhoK)
    (hg : Orbit L g Z) (ht : Transport L om g) :
    ∃ u v : K, rhoK u + Complex.I • rhoK v = Z := by
  obtain ⟨a,W,ha,ca,ht,hW,hw⟩ := ht
  have ho : pull (g 0) om = om := pull_identity hg.zero
  rw [ho] at hW
  obtain ⟨v,hv⟩ := (A.range_iff W).mpr hW
  let p := fun t => composition (g t) (a t)
  have hz (y) : (p 0).e y = y := (hg.zero _).trans (ha _)
  have hc (y) : ContinuousWithinAt (fun t => (p t).e y) I₀ 0 := by
    have hh := (continuousWithinAt_id (s := I₀) (x := (0:ℝ))).prodMk
      (ca y)
    exact (hg.continuous ((a 0).e y)).tendsto.comp hh.tendsto
  have hs (t) (t' : t ∈ I₀) : Stabilizes L om (p t) := by
    obtain ⟨_,hg'⟩ := hg.lift t t'
    obtain ⟨hk,_,ha'⟩ := ht t t'
    exact ⟨(pull_composition (g t) (a t)).trans (hk.trans ho),compose_lifts hg' ha'⟩
  obtain ⟨u,hu⟩ := A.recover hz hc hs _ (orbit_velocity hg ha ca hw)
  refine ⟨u,-v,patch_ext ?_⟩
  intro c x hx
  rw [patch_add,hu c x hx,patch_csmul,map_neg,hv]
  have hn : patchField (-W) c x = -patchField W c x := by
    unfold patchField
    exact map_neg _ _
  rw [hn,smul_neg,add_neg_cancel_right]

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

/-- The infinitesimal action on a compact polarized manifold splits
into the compact directions and their imaginary multiples whenever
the orbit paths admit cscK transport with imaginary initial velocity. -/
theorem action_split {G : ComplexManifold.{0}} [Group G.carrier] [ChartedSpace K J]
    {C : Frame J K} (ho : Kahler om) (hL : InChernClass L om)
    (hom : J →* G.carrier) (ρ : G.model →ₗ[ℂ] holFields (Coord n) Y)
    (inj : Function.Injective ρ)
    (A : CompactAction L om C ((ρ.restrictScalars ℝ).comp
      (tangentD ℝ K G.model (fun j => hom j) 1).toLinearMap))
    (tr : ∀ v, ∃ g : ℝ → Bihol n Y, Orbit L g (ρ v) ∧ Transport L om g) :
    Function.Bijective (fun z : K × K =>
      tangentD ℝ K G.model (fun j => hom j) 1 z.1 +
      Complex.I • tangentD ℝ K G.model (fun j => hom j) 1 z.2) := by
  let d := tangentD ℝ K G.model (fun j => hom j) 1
  let r := (ρ.restrictScalars ℝ).comp d.toLinearMap
  have mem (u) : r u ∈ hamiltonians om :=
    (mem_hamiltonians _).mpr ((infinitesimal_iff ho hL _).mp (A.generated u))
  have eq (u v : K) (he : r u + Complex.I • r v = 0) : u = 0 ∧ v = 0 := by
    have hv : r v = 0 := totally_real ho (mem v) (by
      rw [show Complex.I • r v = -r u from eq_neg_of_add_eq_zero_right he]
      exact (hamiltonians om).neg_mem (mem u))
    rw [hv,smul_zero,add_zero] at he
    exact ⟨A.immersion (he.trans (map_zero r).symm),A.immersion (hv.trans (map_zero r).symm)⟩
  constructor
  · intro x y h
    have hρ := congrArg ρ h
    simp only [map_add,map_smul] at hρ
    change r x.1 + Complex.I • r x.2 = r y.1 + Complex.I • r y.2 at hρ
    have hx : r (x.1-y.1) + Complex.I • r (x.2-y.2) = 0 := by
      rw [map_sub,map_sub,smul_sub]
      calc
        _ = (r x.1 + Complex.I • r x.2) - (r y.1 + Complex.I • r y.2) := by abel
        _ = 0 := sub_eq_zero.mpr hρ
    obtain ⟨h₁,h₂⟩ := eq _ _ hx
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
  · intro v
    obtain ⟨g,hg,ht⟩ := tr v
    obtain ⟨x,y,hxy⟩ := velocity_decomposition A hg ht
    refine ⟨(x,y),inj ?_⟩
    rw [map_add,map_smul]
    exact hxy

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end
