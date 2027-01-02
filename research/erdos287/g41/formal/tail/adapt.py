def adapt(name, body):
    body = body.replace("import Mathlib.Data.Real.Basic\n", "import Mathlib.Basic.Real.Basic\n")
    import re
    for old, new in [
        ('if_pos','ite_eq_left'),('if_neg','ite_eq_right'),
        ('dif_pos','dite_eq_left'), ('dif_neg','dite_eq_right'),
        ('if_true','ite_true'),('if_false','ite_false'),
        ('prod_le_prod','prod_le_prod₀'), ('one_le_prod','one_le_prod₀'),
        ('prod_le_one','prod_le_one₀'),
        ('prod_le_prod_of_subset_of_le_one','prod_le_prod_of_subset_of_le_one₀'),
        ('prod_le_prod_of_subset_of_one_le','prod_le_prod_of_subset_of_one_le₀')]:
        body = re.sub(r"\b" + old + r"\b(?!')", new, body)
    changes = {
      "G41Divisors": [
        [
          "prod_le_prod' (fun p hp => localBound",
          "prod_le_prod (fun p hp => localBound"
        ],
        [
          "by gcongr; norm_num",
          "by gcongr"
        ]
      ],
      "G41Untested": [
        [
          "mul_le_one₀ mu nl nu",
          "(mul_le_of_le_one_left nl mu).trans nu"
        ]
      ],
      "G41MarkRow": [
        [
          "mul_le_one₀ mu nl nu",
          "(mul_le_of_le_one_left nl mu).trans nu"
        ]
      ],
      "G41Average": [
        [
          "mul_le_one₀ du (by linarith : 0 ≤ v-log (N:ℝ))\n    (by linarith : v-log (N:ℝ) ≤ 1)",
          "(mul_le_of_le_one_left (by linarith : 0 ≤ v-log (N:ℝ)) du).trans\n    (by linarith : v-log (N:ℝ) ≤ 1)"
        ]
      ]
    }
    for k, pairs in {
      "G41PartnerSign": [
        [
          "(mul_le_one₀ (bound _) (survivalNonneg (hitRange _ _)) (bound _))",
          "((mul_le_of_le_one_left (survivalNonneg (hitRange _ _)) (bound _)).trans (bound _))"
        ]
      ],
      "G41ShortRows": [
        [
          "apply mul_le_one₀ b (prod_nonneg fun _ _ => abs_nonneg _) _",
          "apply (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) b).trans"
        ]
      ]
    }.items():
        changes.setdefault(k, []).extend(pairs)
    for a, b in changes.get(name, []):
        assert a in body, (name, a)
        body = body.replace(a, b)
    return body
