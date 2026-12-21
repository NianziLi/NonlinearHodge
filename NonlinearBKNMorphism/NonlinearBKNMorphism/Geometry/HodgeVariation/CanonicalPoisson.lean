import NonlinearBKNMorphism.Geometry.HodgeVariation.PoissonSubordinateCover
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Filter Topology Set Complex
open scoped ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Real parts of holomorphic germs in the preferred chart. -/
def HarmonicGerm (x : X) (u : X → ℝ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ x x) ∧
    ∀ᶠ y in 𝓝 x, u y = (f (chartAt ℂ x y)).re

theorem HarmonicGerm.sub {x : X} {u v : X → ℝ}
    (hu : HarmonicGerm x u) (hv : HarmonicGerm x v) :
    HarmonicGerm x (fun y => u y - v y) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨g,hg,he'⟩ := hv
  refine ⟨fun z => f z - g z,hf.sub hg,?_⟩
  filter_upwards [he,he'] with y h h'
  rw [Complex.sub_re,h,h']

/-- For a linear family of local potentials whose differences are harmonic,
one real linear obstruction suffices to correct all the potentials at once. -/
theorem real_correction [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] (h : ComplexAtlas X)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (P : ι → E →ₗ[ℝ] C(X,ℝ))
    (hp : ∀ c i j x, x ∈ U i → x ∈ U j →
      HarmonicGerm x (fun y => P i c y - P j c y)) :
    ∃ d : E →ₗ[ℝ] ℝ, ∀ c, d c = 0 → ∃ v : C(X,ℝ),
      ∀ i x, x ∈ U i → HarmonicGerm x (fun y => P i c y + v y) := by
  obtain ⟨n,a,k,hcover,hprivate,hoverlap,han,hsub⟩ :=
    poissonSubordinateCover h U ho hc
  have hu (i : ℕ) (x : X) (hx : x ∈ (a i).inside) : x ∈ U (k i) :=
    hsub i ⟨hx.1,Metric.ball_subset_closedBall hx.2⟩
  let D := fun i => (a i).inside
  let R := fun i => (a i).R
  let H := fun i => P (k i)
  let b := fun i => (R i).comp (H i) - H i
  obtain ⟨w,hw,hD,hstart⟩ := (a 0).harnackWeight
  obtain ⟨S,δ,sol⟩ := simultaneousReplacements D R (a 0).avg (a 0).avgOne (a 0).avgNonneg
    w hw hD hstart hcover hprivate hoverlap (fun i _ => (a i).R_one)
    (fun i _ => (a i).R_monotone) (fun i _ _ hy v => (a i).R_outside v hy)
    (fun i _ v hv _ hy h' _ hz => (a i).R_pos v hv hy h' hz)
  obtain ⟨A,hA⟩ := PeriodDisk.linearRound R b (n+1)
  refine ⟨δ.comp A,?_⟩
  intro c hc'
  let B := fun i => b i c
  have ht (j : ι) (i : ℕ) (x : X) (hj : x ∈ U j) (hx : x ∈ D i) (v : C(X,ℝ)) :
      HarmonicGerm x (fun y => P j c y + (R i v + B i) y) := by
    have hf : HarmonicGerm x (fun y => H i c y + (R i v + B i) y) :=
      PeriodDisk.translatedRealPart (han i) v (H i c) hx (H i c) (Eventually.of_forall fun _ => rfl)
    convert hf.sub (hp c (k i) j x (hu i x hx) hj) using 1
    funext y
    dsimp [H]
    ring
  have hsupp : ∀ i ≤ n, ∀ x ∉ D i, B i x = 0 := by
    intro i _ x hx
    change (a i).R (H i c) x - H i c x = 0
    rw [(a i).R_outside _ hx,sub_self]
  have fixed : ∀ i ≤ n, R i (S (A c)) + B i = S (A c) := by
    change δ (A c) = 0 at hc'
    rw [hA] at hc' ⊢
    refine sol B hsupp ?_ hc'
    intro i _ j _ x hx hx' v u
    have hh := (ht (k i) i x (hu i x hx) hx v).sub (ht (k i) j x (hu i x hx) hx' u)
    simp only [add_sub_add_left_eq_sub] at hh
    exact hh
  refine ⟨S (A c),?_⟩
  intro j x hj
  obtain ⟨i,hi,hx⟩ := hcover x
  have e := ht j i x hj hx (S (A c))
  rw [fixed i hi] at e
  exact e

theorem nonzero_pair (d : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    ∃ c : ℂ × ℂ, c ≠ 0 ∧ d c = 0 ∧ d (I • c) = 0 := by
  let A : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) := I • LinearMap.id
  let L := d.prod (d.comp A)
  have hn : ¬ Function.Injective L := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    simp [Module.finrank_prod] at hh
  obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.mp hn
  have he' : L (x-y) = 0 := by rw [map_sub,he,sub_self]
  exact ⟨x-y,sub_ne_zero.mpr hne,congrArg Prod.fst he',congrArg Prod.snd he'⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
