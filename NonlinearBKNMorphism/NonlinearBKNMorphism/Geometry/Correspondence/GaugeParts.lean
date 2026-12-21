import NonlinearBKNMorphism.Geometry.Correspondence.CompactConjugation
import NonlinearBKNMorphism.Geometry.Correspondence.ComplexCommutator
import NonlinearBKNMorphism.Geometry.Correspondence.LieHomBracket
import NonlinearBKNMorphism.Geometry.Correspondence.PureGaugeFlat

/-!
# The compact and imaginary components of a moving gauge

A real form in the complex Lie algebra gives fixed continuous real
projections to the Lie algebra of the subgroup. Applying them to the
left logarithmic derivative gives the compact connection and the
imaginary coefficient. Their curvature and covariant exterior derivative
are the two parts of the Maurer–Cartan equation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated.GaugeParts

open Filter Global Graphs.Hamiltonian
open scoped Manifold Topology ContDiff

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Z →L[ℝ] E} (hi : Function.Injective ι)
    (σ : CompactConjugation (LinearMap.range ι.toLinearMap))

local notation "𝕚" => Complex.I

/-- The inverse of the map (a,b) ↦ ι a + i ι b. -/
def decompose : E ≃L[ℝ] Z × Z := by
  let A : Z × Z →ₗ[ℝ] E :=
    { toFun u := ι u.1 + 𝕚 • ι u.2
      map_add' u v := by
        simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
        abel
      map_smul' c u := by
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add,smul_comm c 𝕚] }
  have hA : Function.Bijective A := by
    constructor
    · apply (injective_iff_map_eq_zero A).mpr
      rintro ⟨a,b⟩ hx
      have he : 𝕚 • ι b = -ι a := eq_neg_of_add_eq_zero_right
        (show ι a + 𝕚 • ι b = 0 from hx)
      have hb : ι b = 0 := σ.real _ ⟨b,rfl⟩ ⟨-a,(map_neg ι a).trans he.symm⟩
      have ha : ι a = 0 := by
        change ι a + 𝕚 • ι b = 0 at hx
        rwa [hb,smul_zero,add_zero] at hx
      exact Prod.ext (hi (ha.trans (map_zero ι).symm)) (hi (hb.trans (map_zero ι).symm))
    · intro x
      obtain ⟨_,_,⟨a,rfl⟩,⟨b,rfl⟩,hx⟩ := σ.split x
      exact ⟨(a,b),hx.symm⟩
  exact (LinearEquiv.ofBijective A hA).symm.toContinuousLinearEquiv

def re : E →L[ℝ] Z :=
  (ContinuousLinearMap.fst ℝ Z Z).comp (decompose hi σ).toContinuousLinearMap

def im : E →L[ℝ] Z :=
  (ContinuousLinearMap.snd ℝ Z Z).comp (decompose hi σ).toContinuousLinearMap

theorem re_im (x : E) : ι (re hi σ x) + 𝕚 • ι (im hi σ x) = x :=
  (decompose hi σ).symm_apply_apply x

theorem re_apply (a b : Z) : re hi σ (ι a + 𝕚 • ι b) = a :=
  congrArg Prod.fst ((decompose hi σ).apply_symm_apply (a,b))

theorem im_apply (a b : Z) : im hi σ (ι a + 𝕚 • ι b) = b :=
  congrArg Prod.snd ((decompose hi σ).apply_symm_apply (a,b))

open private gauged_deriv nearby_diff from
  NonlinearBKNMorphism.Geometry.Correspondence.PureGaugeFlat

variable {G B : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {g : B → G} {s : B}

local notation "JE" => 𝓘(ℝ,E)
local notation "JB" => 𝓘(ℝ,B)

/-- The logarithmic derivative as a continuous linear operator. -/
def form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    (g : B → G) (s : B) : B →L[ℝ] E :=
  (D E E (fun v : G => (g s)⁻¹ * v) (g s)).comp (D B E g s)

def M (g : B → G) (s : B) : B →L[ℝ] Z := (re hi σ).comp (form E g s)

def ψ (g : B → G) (s : B) : B →L[ℝ] Z := (im hi σ).comp (form E g s)

theorem split (g : B → G) (s a : B) :
    gaugeForm E g s a = ι (M hi σ g s a) + 𝕚 • ι (ψ hi σ g s a) :=
  (re_im hi σ _).symm

theorem compact_double (g : B → G) (s a : B) :
    (2 : ℕ) • ι (M hi σ g s a) = σ.realLinear (gaugeForm E g s a) + gaugeForm E g s a := by
  have hf (v : Z) : σ.realLinear (ι v) = ι v := σ.fixed ⟨v,rfl⟩
  rw [split hi σ g s a,map_add,σ.apply_I,hf,hf,two_smul]
  abel

variable [LieGroup 𝓘(ℝ,E) ∞ G]

omit [FiniteDimensional ℂ E] in
theorem form_smooth (hg : ContMDiffAt JB JE ∞ g s) : ContDiffAt ℝ ∞ (form E g) s := by
  let e := chartAt E (1 : G)
  let f : B → B → E := fun t u => e ((g t)⁻¹ * g u)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (s,s) := by
    have hx : ContMDiffAt 𝓘(ℝ,B × B) JE ∞ (fun z => g z.1) (s,s) :=
      hg.comp (f := Prod.fst) (s,s) contDiffAt_fst.contMDiffAt
    have hy : ContMDiffAt 𝓘(ℝ,B × B) JE ∞ (fun z => g z.2) (s,s) :=
      hg.comp (f := Prod.snd) (s,s) contDiffAt_snd.contMDiffAt
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp (g := ⇑e) (s,s) ?_ (hx.inv.mul hy)
    change ContMDiffAt JE JE ∞ e ((g s)⁻¹ * g s)
    rw [inv_mul_cancel]
    exact (contMDiffOn_chart (I := JE) (x := (1 : G))).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have h : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (f t) t) s :=
    ContDiffAt.fderiv (f := f) (g := id) (m := ∞) hf contDiffAt_id (by simp)
  apply h.congr_of_eventuallyEq
  filter_upwards [nearby_diff hg] with t ht
  exact ContinuousLinearMap.ext fun a => (gauged_deriv ht a).symm

theorem M_smooth (hg : ContMDiffAt JB JE ∞ g s) :
    ContDiffAt ℝ ∞ (M hi σ g) s :=
  contDiffAt_const.clm_comp (form_smooth hg)

theorem ψ_smooth (hg : ContMDiffAt JB JE ∞ g s) :
    ContDiffAt ℝ ∞ (ψ hi σ g) s :=
  contDiffAt_const.clm_comp (form_smooth hg)

private theorem projected_flat (P : E →L[ℝ] Z) (hg : ContMDiffAt JB JE ∞ g s)
    (a c : B) :
    fderiv ℝ (fun t => P (gaugeForm E g t c)) s a -
      fderiv ℝ (fun t => P (gaugeForm E g t a)) s c +
      P (commutator G (gaugeForm E g s a) (gaugeForm E g s c)) = 0 := by
  have hd (v : B) : fderiv ℝ (fun t => P (gaugeForm E g t v)) s =
      P.comp (fderiv ℝ (fun t => gaugeForm E g t v) s) :=
    (P.hasFDerivAt.comp s ((gaugeForm_smooth hg v).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hd,hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← map_sub,← map_add,gaugeForm_flat hg,map_zero]

variable {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace Z H]
    [LieGroup 𝓘(ℝ,Z) ∞ H] [LieGroup 𝓘(ℂ,E) ∞ G]
    (j : H →* G) (hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ j)

local notation "J" => D Z E j 1

omit [FiniteDimensional ℂ E] in
include hj in
private theorem bracket_apply (u v w y : Z) :
    commutator G (J u + 𝕚 • J v) (J w + 𝕚 • J y) =
      J (commutator H u w - commutator H v y) +
        𝕚 • J (commutator H u y + commutator H v w) := by
  have hC := commutator_bilinear (G := G) (E := E)
  simp only [hC.add_left,hC.add_right,hC.smul_left,hC.smul_right,map_add,map_sub,
    map_commutator j hj,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

variable (hi : Function.Injective (D Z E j 1))
    (σ : CompactConjugation (LinearMap.range (D Z E j 1).toLinearMap))

include hj

/-- The two imaginary factors in the Lie bracket produce a minus sign.
Moving that term across the flatness equation gives the positive sign below. -/
theorem curvature (hg : ContMDiffAt JB JE ∞ g s) (a c : B) :
    FiberFrame.curvature (commutator H) (M hi σ g) s a c =
      commutator H (ψ hi σ g s a) (ψ hi σ g s c) := by
  have hm := projected_flat (re hi σ) hg a c
  rw [split hi σ g s a,split hi σ g s c,bracket_apply j hj,re_apply,← add_sub_assoc] at hm
  exact sub_eq_zero.mp hm

/-- The imaginary coefficient is covariantly closed. -/
theorem imaginary_closed (hg : ContMDiffAt JB JE ∞ g s) (a c : B) :
    fderiv ℝ (fun t => ψ hi σ g t c) s a -
      fderiv ℝ (fun t => ψ hi σ g t a) s c +
      (commutator H (M hi σ g s a) (ψ hi σ g s c) +
        commutator H (ψ hi σ g s a) (M hi σ g s c)) = 0 := by
  have hm := projected_flat (im hi σ) hg a c
  rw [split hi σ g s a,split hi σ g s c,bracket_apply j hj,im_apply] at hm
  exact hm

end NonlinearBKNMorphism.Coupling.Associated.GaugeParts
