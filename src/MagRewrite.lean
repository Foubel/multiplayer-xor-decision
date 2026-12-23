import MagZOrbit

/-!
Élimination d'une lettre dont le poids est inférieur au degré requis.
Les nouveaux générateurs utilisent seulement des commutateurs itérés
d'indice naturel. Le rang de la base peut être infini.
-/

namespace XG.MW

theorem rewrite_exists : Rewrite := by
  intro X w _ a N ha z hz
  exact Rewriter.conjugate_of_count_zero a (Rewriter.count_eq_zero a ha hz)

end XG.MW

