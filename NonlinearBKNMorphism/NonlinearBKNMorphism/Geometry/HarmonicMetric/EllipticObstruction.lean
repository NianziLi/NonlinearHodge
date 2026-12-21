import NonlinearBKNMorphism.Geometry.HarmonicMetric.RulingObstruction
import NonlinearBKNMorphism.Geometry.HarmonicMetric.EllipticAutomorphisms

/-!
# The obstruction using projective lifts of automorphisms

Instead of prescribing the whole polarized group, we use local
projective matrices of its connected automorphisms in the split
ruling. Only compatibility up to a scalar with the two periods is
needed. The sign lies in the identity component by a continuous
path. Its centrality follows from the elliptic multiplier theorem.
-/

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Algebra.LieGroups.CentralCover

namespace NonlinearBKNMorphism.Polarized.Jumping

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 10


namespace Surface

/-- Coordinates on the universal cover of the elliptic base, written
in the split frame. The value at (0,0) may be filled in by [1:0].
The matrix representative of an automorphism can vary with the
point of the cover. No normalization of its determinant is imposed. -/
structure Ruled (F : Surface) (t : ℝ) where
  G : ComplexManifold.{0}
  [group : Group G.carrier]
  [lie : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  A : PolarizedAction F.L (complexFrame G)
  σ : G.carrier
  path : ∃ γ : ℝ → G.carrier, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = σ
  raw : ℂ → ℂ → ℂ → F.Y
  cover : ∀ y, ∃ z a b, (a ≠ 0 ∨ b ≠ 0) ∧ raw z a b = y
  scale : ∀ z a b k : ℂ, k ≠ 0 → raw z (k*a) (k*b) = raw z a b
  sign : ∀ z a b, (A.act σ).e (raw z a b) = raw z a (-b)
  matrix : ∀ k ∈ connectedComponent (1 : G.carrier),
    ∃ (M : ℂ → Lattice.Mat) (f : ℂ → ℂ), Lattice.Mat.Compatible M (Lattice.a t / Lattice.b t) ∧
      ∀ z a b, (a ≠ 0 ∨ b ≠ 0) → (A.act k).e (raw z a b) =
        raw (f z) ((M z).p*a + (M z).q*b) ((M z).r*a + (M z).s*b)
  source : ∀ x ∈ F.p.dom, F.p.param x = raw (x 0) (x 1 + t) (x 1)
  target : ∀ x ∈ F.q.dom, F.q.param x = raw (x 0) (1 + t * x 1) 1
  hp : point t ∈ F.p.dom
  hq : 0 ∈ F.q.dom

attribute [instance] Ruled.group Ruled.lie

namespace Ruled

variable {F : Surface} {t : ℝ} (D : Ruled F t)

theorem germ (ht : t ≠ 0) :
    ∀ᶠ x in 𝓝 (point t), (D.A.act D.σ).e (F.p.param x) = F.q.param (flip t x) := by
  have h₀ : point t 1 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ht)) (by norm_num)
  have h₁ : flip t (point t) ∈ F.q.dom := by rw [flip_point ht]; exact D.hq
  have h₂ : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  filter_upwards [F.p.openDom.eventually_mem D.hp,
    (flip_hol ht).continuousAt.eventually (F.q.openDom.eventually_mem h₁),
    (continuous_apply (1 : Fin 2)).continuousAt.eventually_ne h₀] with x hx hy hn
  rw [D.source x hx,D.sign,D.target _ hy]
  change D.raw (x 0) (x 1 + t) (-(x 1)) =
    D.raw (x 0) (1 + t * (-2 / (t:ℂ) - (x 1)⁻¹)) 1
  rw [← D.scale (x 0) (1 + t * (-2 / (t:ℂ) - (x 1)⁻¹)) 1 (-(x 1)) (neg_ne_zero.mpr hn),
    mul_one]
  congr 1
  field_simp
  ring

theorem involution : D.σ * D.σ = 1 := by
  apply D.A.faithful
  funext y
  obtain ⟨z,a,b,_,rfl⟩ := D.cover y
  change (D.A.act (D.σ * D.σ)).e _ = (D.A.act 1).e _
  rw [D.A.mul,D.A.one,D.sign,D.sign,neg_neg]

theorem connected : D.σ ∈ connectedComponent (1 : D.G.carrier) := by
  obtain ⟨γ,hγ,h₀,h₁⟩ := D.path
  have h := hγ.image_connectedComponent_subset 0
  rw [h₀] at h
  exact h ⟨1,by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,h₁⟩

theorem central (ht : t ≠ 0) (k : D.G.carrier)
    (hk : k ∈ connectedComponent (1 : D.G.carrier)) : k * D.σ = D.σ * k := by
  obtain ⟨M,f,hM,h⟩ := D.matrix k hk
  apply D.A.faithful
  funext y
  obtain ⟨z,a,b,hn,rfl⟩ := D.cover y
  change (D.A.act (k * D.σ)).e _ = (D.A.act (D.σ * k)).e _
  have hn' : a ≠ 0 ∨ -b ≠ 0 := by simpa using hn
  rw [D.A.mul,D.A.mul,D.sign,h _ _ _ hn',h _ _ _ hn,D.sign]
  rcases hM.sign ht z with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [h₁,h₂]
  · simpa [h₁,h₂] using D.scale (f z) ((M z).q*b) (-((M z).r*a)) (-1) (by norm_num)

include D in
theorem forced {om : Forms 2 F.Y} (hc : F.Csc om) (ht : t ≠ 0) :
    t^4 * om F.p (point t) axis (Complex.I • axis) =
      16 * om F.q 0 axis (Complex.I • axis) :=
  norm_relation D.A hc.1 hc.2.1 hc.2.2 D.σ D.involution D.connected (D.central ht) ht
    F.p F.q D.hp D.hq (D.germ ht)

end Ruled
end Surface

/-- Even along a sequence of punctured fibers one cannot have finite
limits for both indicated coefficients with positive target limit. -/
theorem no_convergence {ι : Type*} {l : Filter ι} [l.NeBot]
    {t : ι → ℝ} (ht : Tendsto t l (𝓝[≠] (0:ℝ)))
    (F : ι → Surface) (om : ∀ i, Forms 2 (F i).Y)
    (ruled : ∀ᶠ i in l, Nonempty ((F i).Ruled (t i)))
    (hc : ∀ᶠ i in l, (F i).Csc (om i)) {x y : ℝ} (hy : 0 < y)
    (hp : Tendsto (fun i => om i (F i).p (point (t i)) axis (Complex.I • axis)) l (𝓝 x))
    (hq : Tendsto (fun i => om i (F i).q 0 axis (Complex.I • axis)) l (𝓝 y)) :
    False := by
  have h₁ := ((ht.mono_right nhdsWithin_le_nhds).pow 4).mul hp
  have h₂ := (tendsto_const_nhds (x := (16:ℝ)) (f := l)).mul hq
  have e : (fun i => t i ^ 4 * om i (F i).p (point (t i)) axis (Complex.I • axis))
      =ᶠ[l] (fun i => 16 * om i (F i).q 0 axis (Complex.I • axis)) := by
    filter_upwards [ruled,hc,ht.eventually self_mem_nhdsWithin] with i h h' ht'
    exact h.some.forced h' ht'
  have := tendsto_nhds_unique (h₁.congr' e) h₂
  linarith

end NonlinearBKNMorphism.Polarized.Jumping

