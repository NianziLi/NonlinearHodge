import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerConnectionAffine

/-! # The Kähler lift equations on chart germs -/

noncomputable section
open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.KahlerParallel

open RelativeSymplectic

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The smoothness, relative holomorphicity and metric-preservation
equations of the lift `(b, K b)` at a point. The lift is allowed a
fixed anti-complex-linear part in the base direction. -/
def IsKahlerLiftAt (g : B × V → Form V) (p : B × V) (K : B → B × V → V) : Prop :=
  ∀ b, ContDiffAt ℝ ∞ (K b) p ∧ DifferentiableAt ℂ (fun z => K b (p.1,z)) p.2 ∧
    ∀ u v, horizontalMetricLie g b (K b) p u v = 0

variable {g : B × V → Form V} {p : B × V}

/-- Germs of smooth base one-forms with values in parallel vertical
fields, tested at the specified point. -/
def parallelCorrectionsAt (G : KahlerMetricAt (fun z => g (p.1,z)) p.2) :
    Submodule ℂ (LiftCoefficient B V) where
  carrier := {D | ∀ b, ContDiffAt ℝ ∞ (D b) p ∧
    covariantDerivative G (fun z => D b (p.1,z)) = 0}
  zero_mem' := by
    intro b
    exact ⟨contDiffAt_const, by simp [covariantDerivative]⟩
  add_mem' := by
    intro D E hD hE b
    have hD := hD b
    have hE := hE b
    refine ⟨hD.1.add hE.1, ?_⟩
    let X : V → V := fun z => D b (p.1,z)
    let Y : V → V := fun z => E b (p.1,z)
    have j := (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
    have hX : DifferentiableAt ℝ X p.2 := (hD.1.differentiableAt (by simp)).comp p.2 j
    have hY : DifferentiableAt ℝ Y p.2 := (hE.1.differentiableAt (by simp)).comp p.2 j
    have plus := (hX.hasFDerivAt.add hY.hasFDerivAt).fderiv
    change fderiv ℝ (X + Y) p.2 = _ at plus
    change covariantDerivative G (X + Y) = 0
    have sum : covariantDerivative G (X + Y) = covariantDerivative G X + covariantDerivative G Y := by
      simp only [covariantDerivative, plus, Pi.add_apply, map_add]
      abel
    rw [sum, hD.2, hE.2, add_zero]
  smul_mem' := by
    intro c D hD b
    have eq : (c • D) b = D (c • b) := by rw [LinearMap.smul_apply, map_smul]
    simpa only [eq] using hD (c • b)

/-- The local difference criterion for Lemma 4.9. It applies on a
chart neighborhood and uses only complex linearity of the correction. -/
theorem isKahlerLiftAt_add_iff (G : KahlerMetricAt (fun z => g (p.1,z)) p.2)
    (hg : DifferentiableAt ℝ g p) {K : B → B × V → V} (hK : IsKahlerLiftAt g p K)
    (D : LiftCoefficient B V) :
    IsKahlerLiftAt g p (fun b => K b + D b) ↔ D ∈ parallelCorrectionsAt G := by
  have j := (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
  have dg : DifferentiableAt ℝ g (p.1,p.2) := hg
  have dg' : DifferentiableAt ℝ (fun z => g (p.1,z)) p.2 :=
    DifferentiableAt.comp (f := fun z => (p.1,z)) (g := g) p.2 dg j
  have criterion (b : B) (hD : DifferentiableAt ℝ (D b) p) :
      covariantDerivative G (fun z => D b (p.1,z)) = 0 ↔
        DifferentiableAt ℂ (fun z => D b (p.1,z)) p.2 ∧ ∀ u v,
          metricLie (fun z => g (p.1,z)) (fun z => D b (p.1,z)) p.2 u v = 0 ∧
          metricLie (fun z => g (p.1,z)) (fun z => D (Complex.I • b) (p.1,z)) p.2 u v = 0 := by
    have rot : (fun z => D (Complex.I • b) (p.1,z)) =
        (fun z => Complex.I • D b (p.1,z)) := by
      funext z
      rw [map_smul]
      rfl
    rw [rot]
    exact parallel_iff_holomorphic_killing_pair G dg' (hD.comp p.2 j)
  constructor
  · intro h b
    have d (a : B) : ContDiffAt ℝ ∞ (D a) p := by
      have s := (h a).1.sub (hK a).1
      simpa only [Pi.add_apply, add_sub_cancel_left] using s
    have kills (a : B) (u v : V) :
        metricLie (fun z => g (p.1,z)) (fun z => D a (p.1,z)) p.2 u v = 0 := by
      have e := horizontalMetricLie_add g a p u v hg ((hK a).1.differentiableAt (by simp))
        ((d a).differentiableAt (by simp))
      rw [(h a).2.2 u v, (hK a).2.2 u v, zero_add] at e
      exact e.symm
    have hol : DifferentiableAt ℂ (fun z => D b (p.1,z)) p.2 := by
      have d := (h b).2.1.sub (hK b).2.1
      change DifferentiableAt ℂ ((fun z => K b (p.1,z)) + (fun z => D b (p.1,z)) -
        (fun z => K b (p.1,z))) p.2 at d
      rwa [add_sub_cancel_left] at d
    exact ⟨d b, (criterion b ((d b).differentiableAt (by simp))).2
      ⟨hol, fun u v => ⟨kills b u v, kills (Complex.I • b) u v⟩⟩⟩
  · intro h b
    have hb := h b
    have e := (criterion b (hb.1.differentiableAt (by simp))).1 hb.2
    refine ⟨(hK b).1.add hb.1, (hK b).2.1.add e.1, fun u v => ?_⟩
    rw [horizontalMetricLie_add g b p u v hg ((hK b).1.differentiableAt (by simp))
      (hb.1.differentiableAt (by simp)), (hK b).2.2 u v, (e.2 u v).1, add_zero]

end NonlinearHodge.PaperGeometry.KahlerParallel
