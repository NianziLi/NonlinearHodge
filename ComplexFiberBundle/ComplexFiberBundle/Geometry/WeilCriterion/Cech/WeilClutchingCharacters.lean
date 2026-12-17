import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCharacterWindingDetection

/-! # Character degrees in a common clutching frame -/

noncomputable section

open CategoryTheory Topology ContinuousMonoidHom

namespace NonlinearHodge.PaperGeometry.Weil

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Normalize the transition along the oriented boundary to the identity
at its initial point. -/
def basedClutchingLoop {a : G} (t : Path a a) : Path (1 : G) 1 where
  toFun s := t s * a⁻¹
  continuous_toFun := t.continuous.mul continuous_const
  source' := by simp
  target' := by simp

attribute [local instance] Path.Homotopic.setoid

/-- The characteristic element represented by the boundary transition. -/
def clutchingCharacteristic {a : G} (t : Path a a) : FundamentalGroup G (1 : G) :=
  FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) ⟦basedClutchingLoop t⟧

/-- The degree computed by the winding number of a linear transition on
the oriented clutching boundary. -/
def lineClutchingDegree {b : ℂˣ} (t : Path b b) : ℤ :=
  complexUnitsWindingEquiv (Additive.ofMul (clutchingCharacteristic t))

theorem basedClutchingLoop_map_character {a : G} (t : Path a a) (χ : G →ₜ* ℂˣ) :
    (((basedClutchingLoop t).map χ.continuous).cast (map_one χ).symm (map_one χ).symm) =
      basedClutchingLoop (t.map χ.continuous) := by
  apply Path.ext
  funext s
  change χ (t s * a⁻¹) = χ (t s) * (χ a)⁻¹
  rw [map_mul, map_inv]

variable {L : Type} [TopologicalSpace L] [Group L] [IsTopologicalGroup L]
  [SimplyConnectedSpace L] [LocallyPathConnectedSpace G]

/-- The associated line transition is obtained by applying its character
to the principal transition. Its boundary winding is the character
homomorphism on the principal characteristic element. -/
theorem lineClutchingDegree_eq_characterWinding
    (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    {a : G} (t : Path a a) (χ : G →ₜ* ℂˣ) :
    lineClutchingDegree (t.map χ.continuous) =
      characterWindingHom p cover onto χ (Additive.ofMul (clutchingCharacteristic t)) := by
  unfold lineClutchingDegree characterWindingHom
  change complexUnitsWindingEquiv (Additive.ofMul (clutchingCharacteristic (t.map χ.continuous))) =
    complexUnitsWindingEquiv (Additive.ofMul
      (characterOnFundamentalGroup p cover onto χ (clutchingCharacteristic t)))
  unfold clutchingCharacteristic
  rw [characterOnFundamentalGroup_fromPath, basedClutchingLoop_map_character]

/-- If the algebraic degree has been identified with boundary winding
in a pair of clutching frames, the degree of the associated line is
the character applied to the principal characteristic class. -/
theorem degree_eq_characterWinding_of_clutching
    (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    {a : G} (t : Path a a) (χ : G →ₜ* ℂˣ) (degree : ℤ)
    (c : FundamentalGroup G (1 : G))
    (degreeOfTransition : degree = lineClutchingDegree (t.map χ.continuous))
    (classOfTransition : c = clutchingCharacteristic t) :
    degree = characterWindingHom p cover onto χ (Additive.ofMul c) := by
  rw [degreeOfTransition, classOfTransition]
  exact lineClutchingDegree_eq_characterWinding p cover onto t χ

end NonlinearHodge.PaperGeometry.Weil
