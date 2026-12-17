import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalEvolutionWindows
import ComplexFiberBundle.Geometry.HolomorphicConnections.InducedPureConnection

/-!
# Finite horizontal evolutions in adapted coordinates

Li–Sheng, §3.2, proof of Lemma 3.15. We work in the complex fiber bundle
presentation of Lemma 2.14. The charts of the integrable vertical complex
structure are real smooth coordinates (s,z), with s holomorphic and z
holomorphic along fibers. Smooth trivializations over whole base patches
need not preserve the fiber complex structures.

The connection is the actual splitting of Lemma 2.14. Taking the sum
with its conjugate gives a real coordinate equation. Completeness is
required only for paths lifted from time zero. Coordinate smoothness,
including at endpoints, uses successive within derivatives as in §3.2.
-/

noncomputable section
open Set
open scoped Manifold ContDiff
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open NzLean.HolomorphicConnections.HorizontalChain

namespace NzLean.DifferentialGeometry.Bundle214

universe u

private theorem realBlock {H V : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup V] [Module ℝ V] [Module ℂ V] (L : H →ₗ[ℝ] V) (z : CVec H) :
    readCoord L z + readCoord L (barV z) = L (vr z) := by
  rw [readCoord, readCoord, vr_barV, vi_barV, map_neg, smul_neg, ← smul_add]
  rw [show L (vr z) + Complex.I • L (vi z) + (L (vr z) + -(Complex.I • L (vi z))) =
        L (vr z) + L (vr z) by abel, half_complex]

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X S Y : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S} (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)
    (p : Lift10 G)

/-- Given a base coordinate velocity u, invert the base frame at x,
lift by p, and take the differential of the fiber coordinate on the
real vector. The pair (v,w) represents (v + i w)/2, so vr gives
the sum of the lifted vector and its conjugate. -/
def horizontalResponse (c : Coord G) (w : (B × V) × B) : B × V := by
  classical
  exact if hz : w.1 ∈ c.total.target then
    let x := c.total.symm w.1
    let b := (baseFrame G c x (c.total.map_target hz)).symm w.2
    (w.2, fiberD c.total x (vr (p x b)))
  else 0

omit [T2Space X] in
theorem horizontalResponse_at (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (u : B) :
    horizontalResponse G p c (c.total x,u) =
      (u, fiberD c.total x (vr (p x ((baseFrame G c x hx).symm u)))) := by
  have e (z : B × V) (hz : z ∈ c.total.target) :
      horizontalResponse G p c (z,u) =
        (u, fiberD c.total (c.total.symm z)
          (vr (p (c.total.symm z)
            ((baseFrame G c _ (c.total.map_target hz)).symm u)))) := by
    simp only [horizontalResponse, dite_eq_left hz]
  rw [e (c.total x) (c.total.map_source hx)]
  have aux (y : X) (hy : y ∈ c.total.source) (e : y = x) :
      (u, fiberD c.total y (vr (p y ((baseFrame G c y hy).symm u)))) =
      (u, fiberD c.total x (vr (p x ((baseFrame G c x hx).symm u)))) := by
    subst y
    rfl
  exact aux _ _ (c.total.left_inv hx)

omit [T2Space X] in
theorem horizontalResponse_coordinates (hp : IsLift10 G p) (c : Coord G)
    (x : X) (hx : x ∈ c.total.source) (u : B) :
    let b := (baseFrame G c x hx).symm u
    horizontalResponse G p c (c.total x,u) =
      (baseD c.base (f x) (proj G x (vr (p x b))), fiberD c.total x (vr (p x b))) := by
  intro b
  have eq : proj G x (vr (p x b)) = b := congrArg vr (hp.1 x b)
  rw [horizontalResponse_at G p c x hx, eq]
  exact Prod.ext ((baseFrame G c x hx).apply_symm_apply u).symm rfl

omit [T2Space X] in
theorem horizontalResponse_smooth (hp : IsLift10 G p) (c : Coord G) :
    ContDiffOn ℝ ∞ (horizontalResponse G p c) (c.total.target ×ˢ univ) := by
  obtain ⟨g,hg,eg⟩ := hp.2.1 c
  obtain ⟨k,hk,ek⟩ := hp.2.2 c
  refine (contDiff_snd.contDiffOn.prodMk (hg.add hk)).congr ?_
  rintro ⟨z,u⟩ ⟨hz,_⟩
  let x := c.total.symm z
  have hx : x ∈ c.total.source := c.total.map_target hz
  let b := (baseFrame G c x hx).symm u
  have eb : baseD c.base (f x) b = u := (baseFrame G c x hx).apply_symm_apply u
  have ez : c.total x = z := c.total.right_inv hz
  change horizontalResponse G p c (z,u) = (u, g (z,u) + k (z,u))
  have ep := eg x hx b
  have en := ek x hx b
  rw [eb,ez] at ep en
  rw [← ep, ← en, realBlock, ← ez, horizontalResponse_at G p c x hx u]

/-- Coordinate system attached to the given splitting. It uses all
adapted charts of G, including charts crossing real trivializations. -/
def horizontalSystem (hp : IsLift10 G p) : System (Coord G) B (B × V) f where
  base := fun c => c.base
  chart := fun c => c.total
  covers := G.cover
  liesOver := fun c => c.lies_over
  response := horizontalResponse G p
  smooth := horizontalResponse_smooth G p hp

omit [T2Space X] in
theorem horizontalSystem_homogeneous (hp : IsLift10 G p) :
    Homogeneous (horizontalSystem G p hp) := by
  intro c z hz k u
  change z ∈ c.total.target at hz
  let x := c.total.symm z
  have hx : x ∈ c.total.source := c.total.map_target hz
  have ez : c.total x = z := c.total.right_inv hz
  change horizontalResponse G p c (z,k • u) = k • horizontalResponse G p c (z,u)
  rw [← ez, horizontalResponse_at G p c x hx, horizontalResponse_at G p c x hx]
  apply Prod.ext
  · rfl
  change fiberD c.total x (vr (p x ((baseFrame G c x hx).symm (k • u)))) =
    k • fiberD c.total x (vr (p x ((baseFrame G c x hx).symm u)))
  rw [← Complex.coe_smul k u, map_smul, map_smul, vr_smul, Complex.ofReal_re,
    Complex.ofReal_im, zero_smul, sub_zero, map_smul]

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]

/-- Finite transport in adapted charts. In each leg the single chart
measuring all mixed derivatives is a member of Coord G. The domains of
successive legs shrink backwards, so every image lies in the next domain.
The two endpoints may coincide. -/
theorem adaptedLiftWindows (hp : IsLift10 G p)
    (hc : Complete (horizontalSystem G p hp)) (γ : ℝ → S)
    (hg : SmoothPath (horizontalSystem G p hp) γ)
    (a b : ℝ) (ha : a ∈ timeInterval) (hb : b ∈ timeInterval)
    (x : X) (hx : f x = γ a) :
    ∃ h : ℝ → X, h a = x ∧ SmoothLift (horizontalSystem G p hp) h ∧
      Horizontal (horizontalSystem G p hp) γ timeInterval h ∧
      (∀ c, c a = x → Horizontal (horizontalSystem G p hp) γ timeInterval c →
        Set.EqOn c h timeInterval) ∧
      Chain (fun O => ∃ c : Coord G, c.total.source = O) (horizontalSystem G p hp) γ h a b := by
  obtain ⟨h, h0, hs, hh, hu, chain⟩ :=
    chain_of_complete (horizontalSystem_homogeneous G p hp) hc hg ha hb hx
  refine ⟨h, h0, hs, hh, hu, (chain _).mpr ?_⟩
  intro u _
  obtain ⟨c, hc⟩ := G.cover (h u)
  exact ⟨c.total.source, c.total.open_source, hc, c, rfl⟩

end NzLean.DifferentialGeometry.Bundle214
end
