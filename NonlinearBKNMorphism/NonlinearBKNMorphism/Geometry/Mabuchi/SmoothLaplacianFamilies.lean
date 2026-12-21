import NonlinearBKNMorphism.Geometry.Mabuchi.LaplacianTestAverages

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

/-- The two real frame vectors on a coordinate line differ by the
standard complex structure. -/
lemma imaginary_frame (i : Fin n) :
    realFrame n (i,true) = Complex.I • realFrame n (i,false) := by
  funext j
  change complexify (Pi.basisFun ℝ (Fin n × Bool) (i,true)) j =
    Complex.I * complexify (Pi.basisFun ℝ (Fin n × Bool) (i,false)) j
  by_cases h : j = i
  · subst j
    simp [complexify]
  · simp [complexify,h]

private lemma second_direction {f : Coord n → ℝ} {z : Coord n}
    (hf : ContDiffAt ℝ ∞ f z) (v : Coord n) :
    direction v (direction v f) z = fderiv ℝ (fderiv ℝ f) z v v := by
  have hd := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd
  exact DFunLike.congr_fun he.fderiv v

/-- In the normalization dᶜu = -du ∘ J / 2, twice the coordinate
trace of ddc is precisely the flat Laplacian, also in dimension zero. -/
theorem flatLaplace_eq_trace_ddc {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    flatLaplace (u ∘ c.param) z =
      ∑ i : Fin n, 2 * ddc u c z (realFrame n (i,false)) (realFrame n (i,true)) := by
  have hf := (hu.2 c).contDiffAt (c.openDom.mem_nhds hz)
  unfold flatLaplace
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,second_direction hf,second_direction hf]
  unfold ddc
  dsimp only
  rw [imaginary_frame i,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Forms n Y} {F : X → Forms n Y} {φ : X → Y → ℝ} {W : Set X}

/-- Only the n diagonal pairs of real and imaginary coordinate vectors are
needed. The chosen potentials are assumed smooth separately on each fibre. -/
theorem smooth_laplacian_of_diagonal (hΩ : Kahler Ω)
    (hφ : ∀ x ∈ W, SmoothPotential (n := n) (φ x))
    (c : Patch n Y)
    (hf : ∀ i : Fin n, ContDiffOn ℝ ∞
      (fun p : X × Coord n => F p.1 c p.2 (realFrame n (i,false)) (realFrame n (i,true)))
        (W ×ˢ c.dom))
    (he : ∀ x ∈ W, ∀ z ∈ c.dom, ∀ i : Fin n,
      F x c z (realFrame n (i,false)) (realFrame n (i,true)) =
        Ω c z (realFrame n (i,false)) (realFrame n (i,true)) +
        2 * ddc (φ x) c z (realFrame n (i,false)) (realFrame n (i,true))) :
    ContDiffOn ℝ ∞ (fun p : X × Coord n => flatLaplace (φ p.1 ∘ c.param) p.2)
        (W ×ˢ c.dom) := by
  let D := fun (i : Fin n) (p : X × Coord n) =>
    F p.1 c p.2 (realFrame n (i,false)) (realFrame n (i,true)) -
    Ω c p.2 (realFrame n (i,false)) (realFrame n (i,true))
  have hs : ContDiffOn ℝ ∞ (fun p => ∑ i, D i p) (W ×ˢ c.dom) := by
    have h0 : ContDiffOn ℝ ∞ (fun p : X × Coord n => Ω c p.2) (W ×ˢ c.dom) :=
      (hΩ.1 c).1.comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
    apply ContDiffOn.sum
    intro i _
    exact (hf i).sub ((h0.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  apply hs.congr
  intro p hp
  rw [flatLaplace_eq_trace_ddc (hφ p.1 hp.1) c hp.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold D
  rw [he p.1 hp.1 p.2 hp.2 i,add_sub_cancel_left]

/-- Joint smoothness of the flat Laplacians follows from joint smoothness
of the coefficients and the potential relation. Parameter-dependent additive
constants in φ are unrestricted. -/
theorem smooth_laplacian_families (_ho : IsOpen W) (hΩ : Kahler Ω)
    (hf : ∀ (c : Patch n Y) u v, ContDiffOn ℝ ∞
      (fun p : X × Coord n => F p.1 c p.2 u v) (W ×ˢ c.dom))
    (hφ : ∀ x ∈ W, SmoothPotential (n := n) (φ x))
    (he : ∀ x ∈ W, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ u v,
      F x c z u v = Ω c z u v + 2 * ddc (φ x) c z u v)
    (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun p : X × Coord n => flatLaplace (φ p.1 ∘ c.param) p.2)
      (W ×ˢ c.dom) :=
  smooth_laplacian_of_diagonal (F := F) hΩ hφ c (fun _ => hf c _ _)
    (fun x hx z hz _ => he x hx c z hz _ _)

end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
end
