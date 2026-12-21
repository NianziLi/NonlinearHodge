import NonlinearBKNMorphism.Geometry.Correspondence.SubfibrationLifts
import NonlinearBKNMorphism.Geometry.Correspondence.GraphDifferential

/-!
# Horizontal Stokes for a sub-fibration

Instead of transporting compact fibers we integrate horizontally on
the total space. The tangent component of the immersion is removed by
a correction inside the kernel of the projection. This step applies only
to a submersion, so the ramified case is treated separately in §5.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open MeasureTheory Filter Bochner Transgression Coupling
open scoped Manifold Topology

variable {D B E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Z : Type*} [TopologicalSpace X] [ChartedSpace D X]
    [TopologicalSpace Z] [ChartedSpace E Z]
    {M L : X → Type*} [∀ x, NormedAddCommGroup (M x)] [∀ x, InnerProductSpace ℂ (M x)]
    [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {a m n : ℕ} (J : (x : X) → RelativeJet D B (M x))
    [∀ x, (J x).tangent.HasOrthogonalProjection]
    (b : X → Module.Basis (Fin a) ℂ B)
    (d : (x : X) → Fin a → Direction (M x) (L x))

/-- The immersion, connection and vertical identification realize the
operator model, by an identity on all source tangent vectors. -/
structure Realization where
  u : X → Z
  diff : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,E) u
  H : (x : X) → B →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) (u x)
  ι : (x : X) → M x →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) (u x)
  split : ∀ x (v : D), mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) u x v =
    H x ((J x).π v) + ι x ((J x).A v)

variable {J} (R : Realization (Z := Z) (E := E) J)

structure AmbientJet (x : X) (r : B) (h : Z → ℝ) (z : M x) (p q : ℝ) : Prop where
  value : h (R.u x) = p
  diff : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ) h (R.u x)
  parallel : mvfderiv 𝓘(ℝ,E) h (R.u x) (R.H x r) = q
  vertical : ∀ v, mvfderiv 𝓘(ℝ,E) h (R.u x) (R.ι x v) = symp v z

variable [MeasurableSpace D] [MeasurableSpace X] {ν : Measure D} {σ : Measure X}
    {A : VolumeAtlas σ ν}
    {g : HorizontalBalance (n := a) A B m
      (fun x j => (J x).horizontal (b x j))
      (fun x j => (J x).horizontal (Complex.I • b x j))}

/-- In an adapted chart the base slots are constant before
differentiation. A symmetric change-of-chart contribution δ cancels
when the two derivatives are antisymmetrized. -/
structure HorizontalPotentials (g : HorizontalBalance (n := a) A B m
      (fun x j => (J x).horizontal (b x j))
      (fun x j => (J x).horizontal (Complex.I • b x j))) where
  h : Fin A.count → Z → B →L[ℝ] ℝ
  smooth : ∀ i y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (h i ∘ R.u ∘ (A.patch i).chart.symm) y
  tests : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    let r := b x j
    let l := d x j
    ∃ δ : ℝ, AmbientJet R x r (fun z => h i z (g.w i x j))
        (l.ev l.ky) (l.μ l.ky) (alongX l + δ) ∧
      AmbientJet R x (Complex.I • r) (fun z => h i z (g.v i x j))
        (l.ev l.kx) (l.μ l.kx) (alongY l + δ)

variable {R b d}
namespace HorizontalPotentials

variable (p : HorizontalPotentials b d R g)

/-- The semibasic form is constructed by composing the Hamiltonian
covectors with the original immersion. -/
def form : g.Form where
  α i := p.h i ∘ R.u ∘ (A.patch i).chart.symm
  smooth := p.smooth
  p x j := (d x j).μ (d x j).kx
  q x j := (d x j).μ (d x j).ky
  first i x hx j := by
    obtain ⟨_,_,t⟩ := p.tests i x hx j
    simp only [Function.comp_apply, (A.patch i).chart.left_inv hx]
    exact t.value
  second i x hx j := by
    obtain ⟨_,t,_⟩ := p.tests i x hx j
    simp only [Function.comp_apply, (A.patch i).chart.left_inv hx]
    exact t.value

theorem derivative (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (r w : B) {z : M x} {m n : ℝ}
    (hh : AmbientJet R x r (fun t => p.h i t w) z m n) :
    fderiv ℝ (p.form.α i) ((A.patch i).chart x)
      (mvfderiv 𝓘(ℝ,D) (A.patch i).chart x ((J x).horizontal r)) w =
      n + symp ((J x).A ((J x).horizontal r)) z := by
  have h := graph_differential (a := p.form.α i) (h := fun _ => 0)
    (k := fun t => p.h i t w) w (A.chart_diff i x hx) (R.diff x)
    ((p.form.smooth i _ ((A.patch i).chart.map_source hx)).differentiableAt one_ne_zero)
    mdifferentiableAt_const hh.diff (by
      filter_upwards [(A.patch i).chart.open_source.mem_nhds hx] with y hy
      simp [form, (A.patch i).chart.left_inv hy]) ((J x).horizontal r)
  rw [h, mvfderiv_const]
  change (0 : ℝ) + _ = _
  rw [zero_add, R.split, (J x).horizontal_proj, map_add,
    hh.parallel, hh.vertical]

/-- The horizontal trace on the total space, with the two normals
evaluated on arbitrary initial lifts. -/
theorem horizontal_trace (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (hc : Frame.Compatible (fun y j => (J y).op.atVector ((J y).lift (b y j))) d) :
    p.form.trace i x = ∑ j, -(((J x).coeff (b x j)).conjugateEnergy -
      ((J x).coeff (b x j)).energy) / 2 := by
  unfold HorizontalBalance.Form.trace
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨δ, hp, hq⟩ := p.tests i x hx j
  refine (congrArg₂ (· - ·) (p.derivative i x hx (b x j) _ hp)
    (p.derivative i x hx (Complex.I • b x j) _ hq)).trans ?_
  rw [(J x).horizontal_image, (J x).horizontal_image,
    ← (J x).normal_real, ← (J x).normal_imag]
  have ht := congrArg ((J x).tangentᗮ.starProjection) (hc.theta x j)
  have hb := congrArg ((J x).tangentᗮ.starProjection) (hc.thetaBar x j)
  have hr := (J x).horizontal_mem (b x j)
  have hi := (J x).horizontal_mem (Complex.I • b x j)
  rw [(J x).horizontal_image, ← (J x).normal_real] at hr
  rw [(J x).horizontal_image, ← (J x).normal_imag] at hi
  have hh := normal_harmonic_pair (d x j) (J x).tangent (c := (J x).coeff (b x j))
    ht hb hr hi (hc.preserves x j) (hc.pseudo x j)
  rw [← hh]
  ring

variable [BorelSpace D] [Measure.IsAddHaarMeasure ν] [OpensMeasurableSpace X]
    [FiniteDimensional ℝ D] [FiniteDimensional ℂ D]

include p in
theorem horizontal_flat_to_higgs
    (hc : Frame.Compatible (fun y j => (J y).op.atVector ((J y).lift (b y j))) d)
    (h : ∀ x, (J x).Flat) : ∀ x, (J x).Higgs := by
  let c := fun x j => (J x).coeff (b x j)
  have flat (x j) : (c x j).IsFlat := (J x).flat_iff.mp (h x) _
  have zero (x j) : (c x j).energy = 0 := (c x j).energy_zero_iff.mpr (flat x j)
  let ρ (x : X) := ∑ j, -((c x j).conjugateEnergy - (c x j).energy) / 2
  have sign (x j) : -((c x j).conjugateEnergy - (c x j).energy) / 2 ≤ 0 := by
    rw [zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (c x j).conjugate_nonneg) (by norm_num)
  have hv := p.form.vanish ρ (fun i x hx => (p.horizontal_trace i x hx hc).symm)
    (fun x => Finset.sum_nonpos fun j _ => sign x j)
  have hh : Frame.Higgs c := by
    intro x j
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => sign x k)).mp (hv x) j
      (Finset.mem_univ _)
    rw [zero, sub_zero, (flat x j).conjugate_eq] at hz
    apply (c x j).doublePrime_zero_iff.mp
    linarith only [hz]
  let f := fun (_ : X) => Module.finBasis ℂ D
  have total := (Frame.fromRelative (fun x => (J x).op) (fun x => (J x).tangent)
    (fun x => (J x).π) (fun x => (J x).lift) f b (fun x => (J x).projects)
    (fun x => (J x).vertical)).higgs hh
  exact fun x => ((J x).higgs_frame (f x)).mpr (total x)

end HorizontalPotentials
end NonlinearBKNMorphism.Subfibrations
