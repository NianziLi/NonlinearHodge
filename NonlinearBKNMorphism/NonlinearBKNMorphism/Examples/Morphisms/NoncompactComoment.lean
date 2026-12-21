import NonlinearBKNMorphism.Examples.Morphisms.NoncompactKahler

/-!
# Example 6.13 — the comoment on the quotient

The real rotation algebra has a global generator because multiplication by
a nonzero scalar preserves the infinitesimal circle action. Its comoment is
the previously constructed function of the height on the quotient. The
Hamiltonian and parallelism identities below use the manifold derivative,
the descended two-form and the Kähler connection on the original source.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Translation VectorField Graphs.ComplexCoordinates
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

local notation "R" => 𝓘(ℝ, ℂ × ℂ)
local notation "S" => 𝓘(ℝ, ℂ)
local notation "L" => 𝓘(ℝ, ℝ)
local notation "X" => Source q h₀ h₁
local notation "π₀" => projection q h₀ h₁

/-- The rotation field of a fixed speed, in the canonical tangent coordinates. -/
def rotationField (t : ℝ) (x : X) : TangentSpace R x :=
  (0,Metric.rotation t (chartAt (ℂ × ℂ) x x).2)

theorem rotation_vertical (t : ℝ) (x : X) :
    mfderiv R S π₀ x (rotationField q h₀ h₁ t x) = 0 :=
  projection_derivative q h₀ h₁ ℝ x _

theorem rotation_faithful (x : X) : Function.Injective (fun t => rotationField q h₀ h₁ t x) := by
  have hz : (chartAt (ℂ × ℂ) x x).2 ≠ 0 :=
    ((chartAt (ℂ × ℂ) x).map_source (mem_chart_source _ _)).2
  intro t u h
  exact Metric.rotation_injective _ hz (congrArg (fun v : ℂ × ℂ => v.2) h)

theorem rotation_chart (b : ℂ) (x : X) (hx : x ∈ (chart q h₀ h₁ b).source) (t : ℝ) :
    mfderiv R R (chart q h₀ h₁ b) x (rotationField q h₀ h₁ t x) =
      (0,Metric.rotation t (chart q h₀ h₁ b x).2) := by
  obtain ⟨m,n,he,hd⟩ := frame_shift q h₀ h₁ b x hx
  rw [he]
  refine (DFunLike.congr_fun hd (rotationField q h₀ h₁ t x)).trans ?_
  exact (Metric.shift_deriv q m n (chartAt (ℂ × ℂ) x x) (rotationField q h₀ h₁ t x)).trans
    (Prod.ext rfl (Metric.shift_coeff q m n (chartAt (ℂ × ℂ) x x) ((t : ℂ) * I)).symm)

theorem globalMu_linear (x : X) : IsLinearMap ℝ (Metric.globalMu q h₀ h₁ x) :=
  ⟨fun _ _ => add_mul _ _ _,fun _ _ => mul_assoc _ _ _⟩

theorem globalMu_smooth :
    ContMDiff ((R).prod L) L ∞ (fun p : X × ℝ => Metric.globalMu q h₀ h₁ p.1 p.2) := by
  intro p
  let c := chartAt (ℂ × ℂ) p.1
  have hc : ContMDiffAt R R ∞ c p.1 :=
    (contMDiffOn_chart (I := R) (x := p.1) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source _ _))
  have hp : ContMDiffAt ((R).prod L) R ∞ (fun t : X × ℝ => c t.1) p :=
    hc.comp p contMDiffAt_fst
  apply ((Metric.mu_smooth q).contMDiff.contMDiffAt.comp p
    (hp.prodMk_space contMDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (c.open_source.eventually_mem
    (mem_chart_source _ p.1))] with y hy
  exact comoment_chart q h₀ h₁ (center (π₀ p.1)) y.1 hy y.2

/-- A section of the rotation algebra on the base determines a vertical field. -/
def rotationSection (a : Torus → ℝ) (x : X) : TangentSpace R x :=
  rotationField q h₀ h₁ (a (π₀ x)) x

def comoment (a : Torus → ℝ) (x : X) : ℝ :=
  Metric.globalMu q h₀ h₁ x (a (π₀ x))

theorem comoment_smooth (a : Torus → ℝ) (ha : ContMDiff S L ∞ a) :
    ContMDiff R L ∞ (comoment q h₀ h₁ a) := by
  have h : ContMDiff R ((R).prod L) ∞ (fun y : X => (y,a (π₀ y))) :=
    (show ContMDiff R R ∞ (id : X → X) from contMDiff_id).prodMk
      (ha.comp (projection_smooth q h₀ h₁ ℝ))
  have hc := (globalMu_smooth q h₀ h₁).comp h
  exact hc

theorem rotation_linear (x : X) : IsLinearMap ℝ (fun t => rotationField q h₀ h₁ t x) := by
  have h := Metric.rotation_linear (chartAt (ℂ × ℂ) x x).2
  constructor
  · intro t u
    exact Prod.ext (add_zero _).symm (h.map_add t u)
  · intro t u
    exact Prod.ext (smul_zero t).symm (h.map_smul t u)

/-- Smoothness as a section of the tangent bundle uses the chosen chart's
tangent trivialization also at neighboring points. -/
theorem rotationSection_smooth (a : Torus → ℝ) (ha : ContMDiff S L ∞ a) :
    ContMDiff R ((R).prod R) ∞
      (fun x : X => (⟨x,rotationSection q h₀ h₁ a x⟩ : TangentBundle R X)) := by
  intro x
  let c := chartAt (ℂ × ℂ) x
  have hc : ContMDiffAt R R ∞ c x :=
    (contMDiffOn_chart (I := R) (x := x) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source _ _))
  have hm : ContDiff ℝ ∞ (fun u : (ℂ × ℂ) × ℝ => ((0 : ℂ),Metric.rotation u.2 u.1.2)) :=
    contDiff_const.prodMk (((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).mul
      contDiff_fst.snd)
  have hf := hm.contMDiff.contMDiffAt.comp x
    (hc.prodMk_space ((ha.comp (projection_smooth q h₀ h₁ ℝ)) x))
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
  apply hf.congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem (mem_chart_source _ _)] with y hy
  have hd : MDifferentiableAt R R c y :=
    ((contMDiffOn_chart (I := R) (x := x) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have he := rotation_chart q h₀ h₁ (center (π₀ x)) y hy (a (π₀ y))
  rw [TangentBundle.trivializationAt_apply]
  change MDifferentiableAt R R (chart q h₀ h₁ (center (π₀ x))) y at hd
  rw [mfderiv,ite_eq_left hd] at he
  exact he

private def baseRep {F : Type*} (s : Torus) (a : Torus → F) : ℂ → F :=
  a ∘ (chartAt ℂ s).symm

private theorem baseRep_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Torus} {a : Torus → F} (ha : MDifferentiableAt S 𝓘(ℝ,F) a s) :
    DifferentiableAt ℝ (baseRep s a) (chartAt ℂ s s) := by
  have h : DifferentiableWithinAt ℝ (baseRep s a) (Set.range (id : ℂ → ℂ))
      (chartAt ℂ s s) := ha.differentiableWithinAt_writtenInExtChartAt
  rwa [Set.range_id,differentiableWithinAt_univ] at h

private theorem baseRep_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Torus} {a : Torus → F} (ha : MDifferentiableAt S 𝓘(ℝ,F) a s) :
    (show ℂ →L[ℝ] F from mfderiv S 𝓘(ℝ,F) a s) =
      fderiv ℝ (baseRep s a) (chartAt ℂ s s) := by
  unfold mfderiv
  rw [ite_eq_left ha]
  change fderivWithin ℝ (baseRep s a) (Set.range (id : ℂ → ℂ)) (chartAt ℂ s s) = _
  rw [Set.range_id,fderivWithin_univ]

private theorem comoment_deriv (a : Torus → ℝ) (x : X)
    (ha : MDifferentiableAt S L a (π₀ x)) (v : ℂ × ℂ) :
    mfderiv R L (comoment q h₀ h₁ a) x v =
      fderiv ℝ (fun p : ℂ × ℂ => Metric.mu q p.1 p.2 (baseRep (π₀ x) a p.1))
        (chartAt (ℂ × ℂ) x x) v := by
  let c := chartAt (ℂ × ℂ) x
  have h : MDifferentiableAt R ((R).prod L) (fun y : X => (y,a (π₀ y))) x :=
    (show MDifferentiableAt R R (id : X → X) x from mdifferentiableAt_id).prodMk
      (ha.comp x ((projection_smooth q h₀ h₁ ℝ).mdifferentiable (by simp) x))
  have hd' := ((globalMu_smooth q h₀ h₁).mdifferentiable (by simp) (x,a (π₀ x))).comp x h
  have hd : MDifferentiableAt R L (comoment q h₀ h₁ a) x := hd'
  have he : comoment q h₀ h₁ a ∘ c.symm =ᶠ[𝓝 (c x)]
      fun p => Metric.mu q p.1 p.2 (baseRep (π₀ x) a p.1) := by
    filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ _))] with p hp
    have hπ : π₀ (c.symm p) = (chartAt ℂ (π₀ x)).symm p.1 :=
      (congrFun (sheet_symm (center (π₀ x))) p.1).symm
    refine (comoment_chart q h₀ h₁ (center (π₀ x)) (c.symm p) (c.map_target hp)
      (a (π₀ (c.symm p)))).trans ?_
    change Metric.mu q (c (c.symm p)).1 (c (c.symm p)).2 (a (π₀ (c.symm p))) = _
    rw [c.right_inv hp,hπ]
    rfl
  unfold mfderiv
  rw [ite_eq_left hd]
  change fderivWithin ℝ (comoment q h₀ h₁ a ∘ c.symm)
    (Set.range (id : ℂ × ℂ → ℂ × ℂ)) (c x) v = _
  rw [Set.range_id,fderivWithin_univ,he.fderiv_eq]

private theorem mu_fiber_deriv (p : ℂ × ℂ) (w : ℂ) (t : ℝ) :
    fderiv ℝ (fun u : ℂ × ℂ => Metric.mu q u.1 u.2 t) p (0,w) =
      -Metric.omega q p.1 (Metric.rotation t p.2) w := by
  have ht : DifferentiableAt ℝ (fun u : ℂ × ℂ => (u,t)) p :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  have h' := ((Metric.mu_smooth q).differentiable (by simp) (p,t)).comp p ht
  have h : DifferentiableAt ℝ (fun u : ℂ × ℂ => Metric.mu q u.1 u.2 t) p := h'
  have he := (h.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv
  exact (DFunLike.congr_fun he.symm w).trans (Metric.hamiltonian _ _ _ _ _)

/-- The Hamiltonian identity on the kernel of the actual projection derivative. -/
theorem globalMu_hamiltonian (t : ℝ) (x : X) (v : ℂ × ℂ) (hv : mfderiv R S π₀ x v = 0) :
    mfderiv R L (fun y => Metric.globalMu q h₀ h₁ y t) x v =
      -omega q h₀ h₁ x ![rotationField q h₀ h₁ t x,v] := by
  have h : v = (0,v.2) := Prod.ext ((projection_derivative q h₀ h₁ ℝ x v).symm.trans hv) rfl
  rw [h]
  refine (comoment_deriv q h₀ h₁ (fun _ => t) x mdifferentiableAt_const (0,v.2)).trans ?_
  let p := chartAt (ℂ × ℂ) x x
  exact (mu_fiber_deriv q p v.2 t).trans
    (congrArg Neg.neg (Metric.omegaX_vertical q p (Metric.rotation t p.2) v.2).symm)

/-- Horizontal lift in the metric connection, acting on a base vector field
written in the canonical coordinates of the translation torus. -/
def kahlerLift (V : Torus → ℂ) (x : X) : TangentSpace R x :=
  (metricConnection q h₀ h₁).lift x (V (π₀ x))

/-- Differentiation of the speed in the trivial real line over the torus. -/
def speedDerivative (V : Torus → ℂ) (a : Torus → ℝ) (s : Torus) : ℝ :=
  mfderiv S L a s (V s)

/-- Parallelism in every horizontal direction, for a variable section of the
rotation algebra. The bracket identity below identifies the induced connection. -/
theorem comoment_parallel (V : Torus → ℂ) (a : Torus → ℝ) (x : X)
    (ha : MDifferentiableAt S L a (π₀ x)) :
    mfderiv R L (comoment q h₀ h₁ a) x (kahlerLift q h₀ h₁ V x) =
      comoment q h₀ h₁ (speedDerivative V a) x := by
  let s := π₀ x
  let p := chartAt (ℂ × ℂ) x x
  refine (comoment_deriv q h₀ h₁ a x ha _).trans ?_
  refine (Metric.parallel q (fun _ => V s) (baseRep s a) p (baseRep_diff ha)).trans ?_
  refine Eq.trans ?_ (comoment_chart q h₀ h₁ (center s) x (mem_chart_source _ _)
    (speedDerivative V a s)).symm
  exact congrArg (Metric.mu q p.1 p.2) (DFunLike.congr_fun (baseRep_deriv ha).symm (V s))

theorem globalMu_parallel (t : ℝ) (x : X) (w : ℂ) :
    mfderiv R L (fun y => Metric.globalMu q h₀ h₁ y t) x
      ((metricConnection q h₀ h₁).lift x w) = 0 := by
  refine (comoment_parallel q h₀ h₁ (fun _ => w) (fun _ => t) x mdifferentiableAt_const).trans ?_
  simp only [comoment,speedDerivative,mfderiv_const,Metric.globalMu]
  exact zero_mul (Real.exp (height q h₀ h₁ x) ^ 2 / 2)

/-- The descended total form has the same Hamiltonian identity on arbitrary
tangents since the comoment of a fixed speed is horizontally constant. -/
theorem globalMu_hamiltonian_total (t : ℝ) (x : X) (v : ℂ × ℂ) :
    mfderiv R L (fun y => Metric.globalMu q h₀ h₁ y t) x v =
      -omega q h₀ h₁ x ![rotationField q h₀ h₁ t x,v] := by
  let p := chartAt (ℂ × ℂ) x x
  let u : ℂ × ℂ := (0,Metric.vertical q p v)
  let w : ℂ × ℂ := (metricConnection q h₀ h₁).lift x v.1
  have hv : v = u + w := Prod.ext (zero_add v.1).symm (sub_add_cancel v.2 _).symm
  let D : ℂ × ℂ →L[ℝ] ℝ := mfderiv R L (fun y => Metric.globalMu q h₀ h₁ y t) x
  have hw : D w = 0 := globalMu_parallel q h₀ h₁ t x v.1
  have hu : mfderiv R S π₀ x u = 0 := projection_derivative q h₀ h₁ ℝ x u
  refine (congrArg D hv).trans ((map_add D u w).trans ?_)
  rw [hw,add_zero]
  refine (globalMu_hamiltonian q h₀ h₁ t x u hu).trans ?_
  change -Metric.omegaX q p ![(0,Metric.rotation t p.2),(0,Metric.vertical q p v)] =
    -Metric.omegaX q p ![(0,Metric.rotation t p.2),v]
  rw [Metric.omegaX_vertical,Metric.omegaX_apply,Metric.vertical_zero]

/-- Compute brackets by expressing the two fields in a single chart.
No smoothness of the preferred representatives is needed. -/
private theorem bracket_chart (x : X) (Y Z : (y : X) → TangentSpace R y)
    (F G : ℂ × ℂ → ℂ × ℂ)
    (hY : ∀ y ∈ (chartAt (ℂ × ℂ) x).source,
      mfderiv R R (chartAt (ℂ × ℂ) x) y (Y y) = F (chartAt (ℂ × ℂ) x y))
    (hZ : ∀ y ∈ (chartAt (ℂ × ℂ) x).source,
      mfderiv R R (chartAt (ℂ × ℂ) x) y (Z y) = G (chartAt (ℂ × ℂ) x y)) :
    mlieBracket R Y Z x = lieBracket ℝ F G (chartAt (ℂ × ℂ) x x) := by
  let c := chartAt (ℂ × ℂ) x
  have h (U : (y : X) → TangentSpace R y) (H : ℂ × ℂ → ℂ × ℂ)
      (hU : ∀ y ∈ c.source, mfderiv R R c y (U y) = H (c y)) :
      (show ℂ × ℂ → ℂ × ℂ from
        mpullbackWithin R R (extChartAt R x).symm U (Set.range R)) =ᶠ[𝓝 (c x)] H := by
    filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ _))] with p hp
    have hp' : p ∈ (extChartAt R x).target := by
      rw [extChartAt_target]
      exact ⟨hp, p, rfl⟩
    have hu := hU (c.symm p) (c.map_target hp)
    rw [c.right_inv hp] at hu
    refine Eq.trans ?_ hu
    apply (isInvertible_mfderivWithin_extChartAt_symm hp').inverse_apply_eq.mpr
    exact (DFunLike.congr_fun
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hp') (U (c.symm p))).symm
  have hr : Set.range R = Set.univ := Set.range_id
  rw [mlieBracket,mlieBracketWithin_apply,Set.preimage_univ,Set.univ_inter]
  apply (isInvertible_mfderiv_extChartAt (I := R) (mem_extChartAt_source x)).inverse_apply_eq.mpr
  rw [mfderiv_extChartAt_self,hr]
  let pb (U : (y : X) → TangentSpace R y) : ℂ × ℂ → ℂ × ℂ :=
    mpullbackWithin R R (extChartAt R x).symm U Set.univ
  change lieBracketWithin ℝ (pb Y) (pb Z) Set.univ (c x) = lieBracket ℝ F G (c x)
  rw [lieBracketWithin_univ]
  rw [hr] at h
  exact (h Y F hY).lieBracket_vectorField_eq (h Z G hZ)

private theorem rotationSection_chart (x : X) (a : Torus → ℝ) (y : X)
    (hy : y ∈ (chartAt (ℂ × ℂ) x).source) :
    mfderiv R R (chartAt (ℂ × ℂ) x) y (rotationSection q h₀ h₁ a y) =
      Metric.generator (baseRep (π₀ x) a) (chartAt (ℂ × ℂ) x y) := by
  refine (rotation_chart q h₀ h₁ (center (π₀ x)) y hy (a (π₀ y))).trans ?_
  have he : (chartAt ℂ (π₀ x)).symm (chartAt (ℂ × ℂ) x y).1 = π₀ y :=
    (chartAt ℂ (π₀ x)).left_inv hy
  simp only [Metric.generator,baseRep,Function.comp_apply,he]
  rfl

/-- The bracket with a Kähler horizontal lift differentiates the speed of
rotation. This is the induced connection on the real rotation algebra. -/
theorem rotation_preserves (V : Torus → ℂ) (a : Torus → ℝ) (x : X)
    (hV : MDifferentiableAt S S V (π₀ x)) (ha : MDifferentiableAt S L a (π₀ x)) :
    mlieBracket R (kahlerLift q h₀ h₁ V) (rotationSection q h₀ h₁ a) x =
      rotationSection q h₀ h₁ (speedDerivative V a) x := by
  let s := π₀ x
  let p := chartAt (ℂ × ℂ) x x
  refine (bracket_chart q h₀ h₁ x _ _ (Metric.lift q (baseRep s V))
    (Metric.generator (baseRep s a)) ?_ (rotationSection_chart q h₀ h₁ x a)).trans ?_
  · intro y hy
    refine (liftMetric_chart q h₀ h₁ (center s) y hy (V (π₀ y))).trans ?_
    have he : (chartAt ℂ s).symm (chartAt (ℂ × ℂ) x y).1 = π₀ y :=
      (chartAt ℂ s).left_inv hy
    simp only [Metric.lift,baseRep,Function.comp_apply,he]
    rfl
  · refine (Metric.preserves q _ _ p (baseRep_diff hV) (baseRep_diff ha)).trans ?_
    have he : baseRep s V p.1 = V s :=
      congrArg V ((chartAt ℂ s).left_inv (mem_chart_source _ _))
    change rotationField q h₀ h₁ (fderiv ℝ (baseRep s a) p.1 (baseRep s V p.1)) x = _
    rw [he]
    exact congrArg (fun t => rotationField q h₀ h₁ t x)
      (DFunLike.congr_fun (baseRep_deriv ha).symm (V s))

/-- Equivariance for the abelian rotation algebra on the quotient. -/
theorem globalMu_equivariant (x : X) (t u : ℝ) :
    mlieBracket R (rotationField q h₀ h₁ t) (rotationField q h₀ h₁ u) x =
        rotationField q h₀ h₁ 0 x ∧
      Metric.globalMu q h₀ h₁ x 0 =
        omega q h₀ h₁ x ![rotationField q h₀ h₁ t x,rotationField q h₀ h₁ u x] := by
  let p := chartAt (ℂ × ℂ) x x
  constructor
  · refine (bracket_chart q h₀ h₁ x _ _ (Metric.generator (fun _ => t))
      (Metric.generator (fun _ => u))
      (rotationSection_chart q h₀ h₁ x (fun _ => t))
      (rotationSection_chart q h₀ h₁ x (fun _ => u))).trans ?_
    have hd (r b : ℝ) :
        fderiv ℝ (Metric.generator (fun _ => r)) p (0, Metric.rotation b p.2) =
          (0,Metric.rotation r (Metric.rotation b p.2)) :=
      DFunLike.congr_fun (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) p).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul ((r : ℂ) * I))).fderiv) (0,Metric.rotation b p.2)
    change fderiv ℝ (Metric.generator (fun _ => u)) p (0,Metric.rotation t p.2) -
      fderiv ℝ (Metric.generator (fun _ => t)) p (0,Metric.rotation u p.2) =
      (0,Metric.rotation 0 p.2)
    rw [hd,hd]
    apply Prod.ext
    · exact sub_zero _
    · simp only [Prod.snd_sub,Metric.rotation,ofReal_zero]
      ring
  · refine (comoment_chart q h₀ h₁ (center (π₀ x)) x (mem_chart_source _ _) 0).trans ?_
    exact (Metric.equivariant q p.1 p.2 t u).2.trans
      (Metric.omegaX_vertical q p (Metric.rotation t p.2) (Metric.rotation u p.2)).symm

open Coupling.Global

/-- Flatness of the metric lift itself. In a flat frame the vertical
derivatives are products of commuting real dilation rates. -/
theorem metricConnection_curvature_zero (r : Torus) (x : X)
    (hx : π₀ x ∈ (chartAt ℂ r).source) (a b : ℂ) :
    curvatureAxis (metricConnection q h₀ h₁) r a b x = 0 := by
  let F (u : ℂ) (p : ℂ × ℂ) := Metric.horizontal q p u
  have he (u : ℂ) : horizontalAxis (metricConnection q h₀ h₁) r u =ᶠ[𝓝 x]
      kahlerLift q h₀ h₁ (fun _ => u) := by
    filter_upwards [(projection_continuous q h₀ h₁).continuousAt.eventually
      ((chartAt ℂ r).open_source.eventually_mem hx)] with y hy
    unfold horizontalAxis
    rw [base_axis r u hy]
    rfl
  refine ((he a).mlieBracket_vectorField_eq (he b)).trans ?_
  have hc (u : ℂ) (y : X) (hy : y ∈ (chartAt (ℂ × ℂ) x).source) :
      mfderiv R R (chartAt (ℂ × ℂ) x) y (kahlerLift q h₀ h₁ (fun _ => u) y) =
        F u (chartAt (ℂ × ℂ) x y) :=
    liftMetric_chart q h₀ h₁ (center (π₀ x)) y hy u
  refine (bracket_chart q h₀ h₁ x _ _ _ _ (hc a) (hc b)).trans ?_
  let p := chartAt (ℂ × ℂ) x x
  have hd (u v : ℂ) : fderiv ℝ (F u) p (F v p) =
      (0,(Metric.rate q u : ℂ) * ((Metric.rate q v : ℂ) * p.2)) :=
    DFunLike.congr_fun (((hasFDerivAt_const (𝕜 := ℝ) u p).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (Metric.rate q u : ℂ))).fderiv) (F v p)
  change fderiv ℝ (F b) p (F a p) - fderiv ℝ (F a) p (F b p) = (0 : ℂ × ℂ)
  rw [hd,hd,mul_left_comm (Metric.rate q a : ℂ),sub_self]

end NonlinearBKNMorphism.GraphDegree.Noncompact
